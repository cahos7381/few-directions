module

public import Lift30.Background.Orders.PetalMatching

/-!
# Pruning a free endpoint never increases the total number of unpaired points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Petals

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q R S V W : Finset ℂ} {F L : PlaneMap} {A B C X Y H : Finset ℂˣ}
    {s t d x y z v w : ℂˣ} {a b : ℝ} {g p q u : ℂ}
    {i j k l n h m r N : ℕ}


theorem erase_free (hx : p∈loose S q) : (loose (S.erase p) q).card+1≤(loose S q).card := by
  rw [←card_erase_add_one hx]
  apply Nat.add_le_add_right
  apply card_le_card
  intro z hz
  obtain ⟨ht,hn⟩ := mem_filter.mp hz
  obtain ⟨hne,hz'⟩ := mem_erase.mp ht
  refine mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hz',?_⟩⟩
  rintro ⟨y,hy,he,hh⟩
  rcases eq_or_ne y p with rfl|h
  · exact (mem_filter.mp hx).2 ⟨_,hz',he.symm,(mul_comm ..).trans hh⟩
  exact hn ⟨y,mem_erase.mpr ⟨h,hy⟩,he,hh⟩

theorem erase_any (hp : p≠0) (S : Finset ℂ) (q : ℂ) :
    (loose (S.erase p) q).card≤(loose S q).card+1 := by
  apply le_trans _ (card_insert_le (q/p) (loose S q))
  apply card_le_card
  intro z hz
  obtain ⟨hz,hn⟩ := mem_filter.mp hz
  rcases eq_or_ne z (q/p) with he|he
  · exact mem_insert.mpr (.inl he)
  refine mem_insert_of_mem (mem_filter.mpr ⟨(mem_erase.mp hz).2,?_⟩)
  rintro ⟨y,hy,hne,hm⟩
  exact hn ⟨y,mem_erase.mpr ⟨fun h => he ((eq_div_iff hp).mpr (h ▸ hm)),hy⟩,hne,hm⟩

def missed (S : Finset ℂ) (p q : ℂ) := (loose S p).card+(loose S q).card

theorem prune (hs : UnitSet S) (hu : u∈loose S p ∨ u∈loose S q) :
    u∈S ∧ missed (S.erase u) p q≤missed S p q := by
  have hx : u∈S := hu.elim (fun hh => (mem_filter.mp hh).1) (fun hh => (mem_filter.mp hh).1)
  refine ⟨hx,?_⟩
  have he := erase_any (unit_ne (hs _ hx)) S p
  have hf := erase_any (unit_ne (hs _ hx)) S q
  unfold missed
  rcases hu with h|h <;> have := erase_free h <;> omega

theorem trim (hv : UnitSet V)
    (he : ∀ S⊆V, S.Nonempty → ∃ u, u∈loose S p ∨ u∈loose S q)
    (hn : n≤V.card) :
    ∃ S⊆V, S.card=n ∧ missed S p q≤missed V p q := by
  suffices hh : ∀ j : ℕ, ∀ W⊆V, W.card=n+j →
      ∃ S⊆W, S.card=n ∧ missed S p q≤missed W p q from
    hh (V.card-n) V (Subset.refl _) (by omega)
  intro j
  induction j with
  | zero =>
    intro W _ h
    exact ⟨_,Subset.refl _,h,le_rfl⟩
  | succ j ih =>
    intro W hw hc
    obtain ⟨z,hz⟩ := he _ hw (card_pos.mp (by omega))
    obtain ⟨hx,hm⟩ := prune (S:=W) (fun _ ht => hv _ (hw ht)) hz
    have h₁ := card_erase_add_one hx
    obtain ⟨S,hs,hn,hl⟩ := ih (W.erase z) ((erase_subset ..).trans hw) (by omega)
    exact ⟨_,hs.trans (erase_subset ..),hn,hl.trans hm⟩

end Turn.Petals

end Directions
