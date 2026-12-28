module

public import Directions.Conic.PetalSize

/-!
# Deleting fewer than half a layer preserves every direction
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


theorem move_few {Z : ℂ → ℂ} (hi : Set.InjOn Z ↑(roots h)) (hz : ∀ u∈roots h, Z u∈V)
    (hs : S⊆V) (hr : V.card=S.card+r) :
    ((roots h).filter (fun u => Z u∉S)).card≤r := by
  refine le_trans (card_le_card_of_injOn Z (t:=V \ S) ?_ ?_) ?_
  · intro u hu
    obtain ⟨hu,he⟩ := mem_filter.mp hu
    exact mem_sdiff.mpr ⟨hz _ hu,he⟩
  · exact hi.mono (coe_subset.mpr (filter_subset ..))
  rw [card_sdiff_of_subset hs];omega

theorem collide {Z W : ℂ → ℂ} (h₁ : Set.InjOn Z ↑(roots h))
    (hn : ∀ u∈roots h, Z u * W u=p) :
    ((roots h).filter (fun u => Z u=W u)).card≤2 := by
  let B := (roots h).filter fun u => Z u=W u
  have he (u) (hu : u∈B) : Z u^2=p := by
    obtain ⟨hu,hw⟩ := mem_filter.mp hu
    rw [pow_two,hw,←hn _ hu,hw]
  rcases B.eq_empty_or_nonempty with h₀|⟨u,hu⟩
  · change B.card≤2
    simp [h₀]
  have hs : B.image Z⊆{Z u,-Z u} := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    rw [mem_insert,mem_singleton]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp ((he _ hq).trans (he _ hu).symm)
  have hh := (card_le_card hs).trans card_le_two
  rwa [card_image_of_injOn (h₁.mono (coe_subset.mpr (filter_subset ..)))] at hh

theorem find_pair {Z W : ℂ → ℂ} (h₁ : Set.InjOn Z ↑(roots h)) (h₂ : Set.InjOn W ↑(roots h))
    (hz : ∀ u∈roots h, Z u∈V) (hw : ∀ u∈roots h, W u∈V)
    (hn : ∀ u∈roots h, Z u * W u=p) (hs : S⊆V)
    (hr : V.card=S.card+r) (hh : 2*r+2<h) (hu : UnitSet S) :
    p∈products S := by
  by_contra he
  have ht : roots h⊆((roots h).filter (fun u => Z u∉S)) ∪
      ((roots h).filter (fun u => W u∉S)) ∪ ((roots h).filter (fun u => Z u=W u)) := by
    intro u hq
    by_cases ha : Z u∈S
    · by_cases hb : W u∈S
      · by_cases hl : Z u=W u
        · exact mem_union_right _ (mem_filter.mpr ⟨hq,hl⟩)
        exact (he ((mem_products hu).mpr ⟨_,ha,_,hb,hl,hn _ hq⟩)).elim
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hq,hb⟩))
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hq,ha⟩))
  have := (card_le_card ht).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans
    (Nat.add_le_add (move_few h₁ hz hs hr) (move_few h₂ hw hs hr))) (collide h₁ hn)))
  rw [card_roots (by omega)] at this
  omega

end Turn.Petals

end Directions
