module

public import Addenda.Asymptotics.Burst29Light

/-!
# Thinning conflicts at bounded multiplicity

Colors will be reused independently at each block of ranks. The proof
also selects separated representatives in a single direction row.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Burst

open scoped Classical

variable {β : Type} {W : ℕ} {V : Finset β}

theorem paint (R : β → β → Prop) (hs : ∀ x y, R x y → R y x)
    (hb : ∀ x ∈ V, (V.filter (R x)).card ≤ W) :
    ∃ c : β → Fin (W+1), ∀ x ∈ V, ∀ y ∈ V, x ≠ y → c x = c y → ¬R x y := by
  induction V using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert a S ha ih =>
    have hu : S ⊆ insert a S := subset_insert _ _
    obtain ⟨c,hc⟩ := ih (fun x hx => (card_le_card (filter_subset_filter _ hu)).trans
      (hb x (hu hx)))
    have hh : ((S.filter (R a)).image c).card < (univ : Finset (Fin (W+1))).card := by
      rw [card_univ,Fintype.card_fin]
      exact Nat.lt_succ_of_le ((card_image_le.trans
        (card_le_card (filter_subset_filter _ hu))).trans (hb a (mem_insert_self ..)))
    obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card hh
    let f := Function.update c a j
    have he (x) (hx : x ∈ S) : f x = c x :=
      Function.update_of_ne (show x ≠ a from fun e => ha (e ▸ hx)) _ _
    have hf : f a = j := Function.update_self ..
    have sep (x) (hx : x ∈ S) (h : f a = f x) : ¬R a x := by
      rw [he _ hx,hf] at h
      exact fun hr => hj (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hr⟩,h.symm⟩)
    refine ⟨f,?_⟩
    intro x hx y hy hne h
    rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
    · exact (hne rfl).elim
    · exact sep _ hy' h
    · exact fun hr => sep _ hx' h.symm (hs _ _ hr)
    rw [he _ hx',he _ hy'] at h
    exact hc _ hx' _ hy' hne h

theorem large_color (V : Finset β) (c : β → Fin (W+1)) :
    ∃ U ⊆ V, V.card ≤ (W+1)*U.card ∧ ∀ x ∈ U, ∀ y ∈ U, c x = c y := by
  let A (i : Fin (W+1)) := V.filter fun x => c x = i
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun i => (A i).card) univ_nonempty
  have h := card_le_mul_card_image (f:=c) V (A i).card (fun j _ => hi j (mem_univ _))
  refine ⟨A i,filter_subset ..,?_,fun x hx y hy =>
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
  rw [mul_comm]
  apply h.trans
  exact Nat.mul_le_mul_left _ (by simpa using card_le_univ (V.image c))

theorem separate (R : β → β → Prop) (hs : ∀ x y, R x y → R y x)
    (hb : ∀ x ∈ V, (V.filter (R x)).card ≤ W) :
    ∃ U ⊆ V, V.card ≤ (W+1)*U.card ∧ ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬R x y := by
  obtain ⟨c,hc⟩ := paint R hs hb
  obtain ⟨U,hu,hw,h⟩ := large_color V c
  exact ⟨U,hu,hw,fun x hx y hy hne => hc x (hu hx) y (hu hy) hne (h x hx y hy)⟩

end Directions.BandGap.Escape28.Clock.Burst
