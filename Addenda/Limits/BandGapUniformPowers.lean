module

public import Addenda.Limits.BandGapUniformTransfer

/-!
# Short powers of a unit complex number separate at twice the first step
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {P S : Finset ℂ} {C α D β δ r : ℝ} {M N : ℕ}

variable {x y a b w z : ℂ} {k h : ℕ}

theorem step_upper (hw : ‖w‖ = 1) (k : ℕ) :
    ‖w^k - 1‖ ≤ k * ‖w-1‖ := by
  rw [← geom_sum_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow,hw]

theorem short_sum (hw : ‖w‖ = 1) (hs : (k:ℝ) * ‖w-1‖ ≤ 1/4) :
    ‖(k:ℂ) - ∑ i ∈ Finset.range k, w^i‖ ≤ k * (1/4:ℝ) := by
  have h₁ : (k:ℂ) = ∑ _ ∈ Finset.range k, (1:ℂ) := by simp
  rw [h₁, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h₂ : (k:ℝ) * (1/4:ℝ) = ∑ _ ∈ Finset.range k, (1/4:ℝ) := by simp
  rw [h₂]
  apply sum_le_sum
  intro i hi
  rw [norm_sub_rev]
  have hi' : (i:ℝ) ≤ k := by exact_mod_cast (mem_range.mp hi).le
  exact (step_upper hw i).trans
    ((mul_le_mul_of_nonneg_right hi' (norm_nonneg _)).trans hs)

theorem step_lower (hw : ‖w‖ = 1) (hpos : 0 < ‖w-1‖) (hk : 2 ≤ k)
    (hs : (k:ℝ) * ‖w-1‖ ≤ 1/4) : ‖w-1‖ < ‖w^k - 1‖ := by
  have hh := (norm_sub_norm_le (k:ℂ) (∑ i ∈ Finset.range k, w^i)).trans (short_sum hw hs)
  rw [Complex.norm_natCast] at hh
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hm : 1 < ‖∑ i ∈ Finset.range k, w^i‖ := by linarith
  rw [← geom_sum_mul, norm_mul]
  exact lt_mul_of_one_lt_left hpos hm

end BandGap

end Directions
