/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShelfDyadic

/-!
# Sparse orientation of persistent short edges
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Shelves

open Wiring Rank.Projection Angles
variable {P U V : Finset ℂ} {L M B S K D q n i j t t₁ t₂ a b k : ℕ}
  {x y z u v : ℂ} {up : Bool}


def scales (M : ℕ) :=
  range (Angles.depth M) ×ˢ range (Angles.depth M)

def roster (P : Finset ℂ) (i j L M : ℕ) (x : ℂ) :=
  (scales M).biUnion (choices P i j L x)

def width (L M : ℕ) := Angles.depth M^2*(25*((2*L+1)+(2*L+1)))

theorem roster_bound (hc : Rank.Projection.Clean P) (i j L M : ℕ) (x : ℂ) :
    (roster P i j L M x).card ≤ width L M := by
  apply card_biUnion_le.trans
  refine (sum_le_card_nsmul _ _ _ (fun r _ => choices_size hc i j L x r)).trans ?_
  rw [scales,card_product,card_range,smul_eq_mul,width,sq]

/-- Dual endpoint distances of the pair at the two cuts are the only
parameters controlling the number of candidates. -/
theorem point_to_one (hc : Rank.Projection.Clean P) (hx : x ∈ P) (hy : y ∈ P)
    (hi : i ≤ t) (hj : t ≤ j)
    (h₁ : place P i x < place P i y) (h₂ : place P j x < place P j y)
    (h₃ : place P i y - place P i x ≤ ↑M) (h₄ : place P j y - place P j x ≤ ↑M)
    (hd : place P t y - place P t x ≤ ↑L) :
    y ∈ roster P i j L M x ∨ x ∈ roster P i j L M y := by
  obtain ⟨a,ha,ha₁,ha₂⟩ := bin_scale hc hx h₁ h₃
  obtain ⟨b,hb,hb₁,hb₂⟩ := bin_scale hc hx h₂ h₄
  let r := (a,b)
  have hr : r ∈ scales M := mem_product.mpr ⟨mem_range.mpr ha,mem_range.mpr hb⟩
  let c := index P i j r x
  let d := index P i j r y
  let X := cell P i j r c
  let Y := cell P i j r d
  have hxy : ∀ u ∈ X, ∀ v ∈ Y, place P t u < place P t v :=
    fun _ hu _ hv => cell_separation hc hi hj (c:=c) (d:=d) ha₁ hb₁ hu hv
  obtain ⟨hX,hY⟩ := outermost_pair hc (filter_subset ..) (filter_subset ..)
    (cell_self hx i j r) (cell_self hy i j r) hxy hd
  have hcd : d ∈ vicinity c := by
    simp only [vicinity,c,d,index,r,mem_product,mem_Icc];omega
  have hdc : c ∈ vicinity d := by
    simp only [vicinity,c,d,index,r,mem_product,mem_Icc];omega
  rcases point_at_entry hc (filter_subset ..) (filter_subset ..) hX hY with h|h
  · exact Or.inl (mem_biUnion.mpr ⟨r,hr,mem_biUnion.mpr ⟨d,hcd,mem_union_left _ h⟩⟩)
  exact Or.inr (mem_biUnion.mpr ⟨r,hr,mem_biUnion.mpr ⟨c,hdc,mem_union_right _ h⟩⟩)

theorem point_to_one_global (hc : Rank.Projection.Clean P) (hx : x ∈ P) (hy : y ∈ P)
    (hi : i ≤ t) (hj : t ≤ j)
    (h₁ : place P i x < place P i y) (h₂ : place P j x < place P j y)
    (hd : place P t y - place P t x ≤ ↑L) :
    y ∈ roster P i j L P.card x ∨ x ∈ roster P i j L P.card y := by
  exact point_to_one hc hx hy hi hj h₁ h₂
    ((sub_le_self _ (SpanCount.slot_range hc i hx).1).trans (SpanCount.slot_range hc i hy).2.le)
    ((sub_le_self _ (SpanCount.slot_range hc j hx).1).trans (SpanCount.slot_range hc j hy).2.le) hd

end Directions.BandGap.Lift.Shelves
