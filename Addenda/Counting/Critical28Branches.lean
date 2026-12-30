module

public import Addenda.Counting.Critical28Types

/-!
# Bounding the choices in a quotient with one specified unique representation
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

variable {𝓑 : Finset (Finset ℂ)}

theorem LongRun.few (f : LongRun A) (hs : Solution A T) (hk : 2≤A.card)
    (hc : ∀ X∈𝓑, Solution X T) : 𝓑.card≤2 := by
  obtain ⟨u,g,hu,hg,hd,he⟩ := f
  have ht : T=shift (u^2) (arc g (2*A.card-1)) := by
    have hh := hs.labels
    conv at hh => lhs;rw [he,shift_product,arc_products (by omega)]
    exact hh.symm
  have hsub : 𝓑 ⊆ {shift u (arc g A.card),shift (-u) (arc g A.card)} := by
    intro X hx
    have h := hc _ hx
    have hw := h.width.trans hs.width.symm
    obtain ⟨v,-,hv,he'⟩ := Bands.recover h.unit (show X.card=A.card by omega)
      hk (pow_ne_zero _ (unit_ne hu)) (unit_ne hg)
      (fun i hi hi' => hd i hi (by omega)) (h.labels.trans ht).subset
      (hd _ (by omega) (by omega))
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with rfl|rfl <;> simp [he']
  exact (card_le_card hsub).trans card_le_two

def Allowed (T : Finset ℂ) (b x y : ℂ) : Prop :=
  x*y∈T ∧ (x*y=b*b → x=b)

theorem branch (ht : 2*k=T.card+1) (hu : UnitSet W)
    (hb : ∀ X∈𝓑, Solution X T ∧ Alone X b ∧ X⊆W) :
    𝓑.card ≤ 2^(W.card-k) := by
  induction W using Finset.strongInductionOn generalizing 𝓑 with
  | _ W ih =>
    by_cases he : 𝓑.Nonempty
    · obtain ⟨X,hx⟩ := he
      obtain ⟨s,hs,hx'⟩ := hb X hx
      by_cases hl : W.card≤k
      · have hsub : 𝓑⊆{W} := by
          intro Y hy
          have ht' := (hb _ hy).1.width
          exact mem_singleton.mpr (eq_of_subset_of_card_le (hb _ hy).2.2 (by omega))
        exact (card_le_card hsub).trans (by rw [card_singleton];exact Nat.one_le_pow _ _ (by decide))
      have hno : ∃ u∈W, ∃ v∈W, ¬Allowed T b u v := by
        by_contra! h
        have ho : Alone W b := ⟨hx' hs.1,fun _ hu _ hv => (h _ hu _ hv).2⟩
        have hsub : W*W⊆T := by
          intro z hz
          obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
          exact (h _ hx _ hy).1
        have := ho.lower hu
        have := card_le_card hsub
        omega
      obtain ⟨u,hu',v,hv',hbad⟩ := hno
      let f := fun z : ℂ => 𝓑.filter fun Y => z∉Y
      have hsub : 𝓑⊆f u ∪ f v := by
        intro Y hy
        by_cases hz : u∈Y
        · obtain ⟨g,ho,-⟩ := hb _ hy
          exact mem_union_right _ (mem_filter.mpr ⟨hy,fun hw =>
            hbad ⟨g.labels.subset (mul_mem_mul hz hw),ho.2 _ hz _ hw⟩⟩)
        exact mem_union_left _ (mem_filter.mpr ⟨hy,hz⟩)
      have aux (x : ℂ) (hx : x∈W) : (f x).card≤2^(W.card-1-k) := by
        rw [←card_erase_of_mem hx]
        apply ih _ (erase_ssubset hx) (fun z hz => hu _ (mem_erase.mp hz).2)
        intro Y hy
        obtain ⟨hY,hy'⟩ := mem_filter.mp hy
        obtain ⟨g,ho,hw⟩ := hb _ hY
        exact ⟨g,ho,fun z hz => mem_erase.mpr ⟨fun he => hy' (he ▸ hz),hw hz⟩⟩
      refine (card_le_card hsub).trans ((card_union_le _ _).trans
        ((Nat.add_le_add (aux u hu') (aux v hv')).trans ?_))
      rw [←mul_two,←pow_succ,show W.card-1-k+1=W.card-k by omega]
    rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    exact Nat.zero_le _

theorem choices (ht : UnitSet T) (hw : 2*k=T.card+1) (hb : ‖b‖=1)
    (hc : ∀ X∈𝓑, Solution X T ∧ Alone X b) :
    𝓑.card ≤ 2^(k-1) := by
  have hi : ‖b⁻¹‖=1 := by rw [norm_inv,hb,inv_one]
  have hu := unit_shift hi ht
  rw [show k-1=(shift b⁻¹ T).card-k by rw [shift_size (unit_ne hi)];omega]
  apply branch hw hu
  intro X hx
  obtain ⟨s,f⟩ := hc X hx
  exact ⟨s,f,fun y hy => mem_shift.mpr
    ⟨_,s.labels.subset (mul_mem_mul f.1 hy),inv_mul_cancel_left₀ (unit_ne hb) _⟩⟩

end Critical

end Bands
end Directions
