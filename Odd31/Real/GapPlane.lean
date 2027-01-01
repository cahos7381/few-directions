/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.RealTower.TowerMain

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

namespace Tower

/-! Translation can be made asymptotically cheaper than dilation. -/

open Words

variable {q : ℝ} {n : ℕ}

theorem translate_budget (s : ℕ) (hq : q ≠ 0) (hn : 0 < n) :
    let A := layers q (digits ((n*s)) q n) n
    s * (A.image (· + 1) \ A).card ≤ A.card := by
  let Y := digits ((n*s)) q n
  let A := layers q Y n
  let U (j : ℕ) := (Y.image (· + q^j) \ Y).image fun t => t/q^j
  have hs : A.image (· + 1) \ A ⊆ (range n).biUnion U := by
    intro x hx
    obtain ⟨hx,hm⟩ := mem_sdiff.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,y,hy,rfl⟩ := mem_layers.mp hz
    have he : (y+q^j)/q^j = y/q^j+1 := by rw [add_div,div_self (pow_ne_zero _ hq)]
    refine mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_image.mpr ⟨_,mem_sdiff.mpr
      ⟨mem_image_of_mem _ hy,fun h => hm (mem_layers.mpr ⟨j,hj,_,h,he⟩)⟩,he⟩⟩
  have hv (j : ℕ) (hj : j ∈ range n) : (n*s) * (U j).card ≤ Y.card :=
    (Nat.mul_le_mul_left _ card_image_le).trans (fibre_card q _ (mem_range.mp hj))
  apply le_trans _ (card_le_card (seed_subset q Y hn))
  apply Nat.le_of_mul_le_mul_left _ hn
  change n * (s * (A.image (· + 1) \ A).card) ≤ n * Y.card
  calc
    _ = (n*s) * (A.image (· + 1) \ A).card := by rw [mul_assoc]
    _ ≤ (n*s) * ∑ j∈range n, (U j).card :=
      Nat.mul_le_mul_left _ ((card_le_card hs).trans card_biUnion_le)
    _ = ∑ j∈range n, (n*s) * (U j).card := by rw [mul_sum]
    _ ≤ ∑ _j∈range n, Y.card := sum_le_sum hv
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

theorem angle_budget {A : Finset ℝ} (q : ℝ) (h₀ : (0:ℝ)∈A) (h₁ : (1:ℝ)∈A) :
    (lines (plane q A)).card-A.card-1 ≤
      1 + (A.image (· + 1) \ A).card + (A.image (q * ·) \ A).card := by
  have hm : code 1 ∈ codes (plane q A) := by
    simpa using code_sub_mem (horizontal q h₁) (horizontal q h₀) (by simp)
  have hu := (card_le_card (angles_upper q h₀)).trans (card_insert_le _ _)
  rw [card_image_of_injective _ neg_injective] at hu
  let X := A.image (· + 1)
  let Y := A.image (q * ·)
  have hX := card_union_le A (X \ A)
  have hY := card_union_le (A ∪ X) (Y \ (A ∪ X))
  rw [union_sdiff_self_eq_union] at hX hY
  have hy : (Y \ (A ∪ X)).card ≤ (Y \ A).card :=
    card_le_card (sdiff_subset_sdiff (Subset.refl _) subset_union_left)
  change _ ≤ _ + (X \ A).card + (Y \ A).card
  change _ ≤ (A ∪ X ∪ Y).card + 1 at hu
  rw [←angles_exact hm]
  omega

end Tower

end Boundary

end Directions.Critical
