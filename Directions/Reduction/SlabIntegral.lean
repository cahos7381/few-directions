module

public import Directions.Reduction.SlabPrimitive

/-!
# The exact 1/5120 obstruction for monotone quantiles
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Slab

open scoped Classical Pointwise
variable {m t x q a b d z : ℝ}

open MeasureTheory intervalIntegral
variable {f : ℝ → ℝ}

/-- Test function after subtracting a constant times the total mass. -/
def test (f : ℝ → ℝ) (u : ℝ) : ℝ := |u - 7 / 20| * f u - 3 / 20 * f u

theorem test_integrable (hf : MonotoneOn f (Set.Icc 0 1))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (test f) volume a b := by
  have hi : IntervalIntegrable f volume a b :=
    (hf.mono (by rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha hb)).intervalIntegrable
  exact (hi.continuousOn_mul (g := fun u => |u - 7 / 20|) (by fun_prop)).sub (hi.const_mul _)

theorem left_test (hf : MonotoneOn f (Set.Icc 0 1)) :
    (∫ u in (0 : ℝ)..(7 / 20), test f u) ≤ 7 / 800 * f (1 / 5) := by
  rw [← left_integral]
  refine integral_mono_on (by norm_num)
    (test_integrable hf le_rfl (by norm_num) (by norm_num))
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  intro u hu
  have vu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (by norm_num)⟩
  have vc : 1 / 5 ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  unfold test
  rw [abs_of_nonpos (sub_nonpos.mpr hu.2)]
  rcases le_total u (1 / 5) with l|l
  · linarith only [mul_le_mul_of_nonneg_left (hf vu vc l) (sub_nonneg.mpr l)]
  · linarith only [mul_le_mul_of_nonpos_left (hf vc vu l) (sub_nonpos.mpr l)]

theorem middle_test (hf : MonotoneOn f (Set.Icc 0 1)) :
    (∫ u : ℝ in (7 / 20)..(1 / 2), test f u) ≤ -9 / 800 * f (1 / 5) := by
  rw [← middle_integral]
  refine integral_mono_on (by norm_num)
    (test_integrable hf (by norm_num) (by norm_num) (by norm_num))
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  intro u hu
  have vu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (by norm_num) hu.1, hu.2.trans (by norm_num)⟩
  have vc : 1 / 5 ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  unfold test
  rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
  linarith only [mul_le_mul_of_nonpos_left (hf vc vu (le_trans (by norm_num) hu.1))
    (sub_nonpos.mpr hu.2)]

theorem right_test (hf : MonotoneOn f (Set.Icc 0 1))
    (hcap : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1, f u ≤ cap u) :
    (∫ u : ℝ in (1 / 2)..1, test f u) ≤ 179 / 1024 := by
  rw [← cap_integral]
  refine integral_mono_on (by norm_num)
    (test_integrable hf (by norm_num) (by norm_num) le_rfl)
    (by unfold cap; exact Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  intro u hu
  unfold test
  rw [abs_of_nonneg (sub_nonneg.mpr (le_trans (by norm_num) hu.1))]
  linarith only [mul_le_mul_of_nonneg_left (hcap u hu) (sub_nonneg.mpr hu.1)]

theorem bound_test (hf : MonotoneOn f (Set.Icc 0 1))
    (hcap : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1, f u ≤ cap u) :
    (∫ u : ℝ in 0..1, test f u) ≤ 179 / 1024 - f (1 / 5) / 400 := by
  have hl := test_integrable hf le_rfl (by norm_num : (0 : ℝ) ≤ 7 / 20) (by norm_num)
  have hm := test_integrable hf (by norm_num) (by norm_num : (7 / 20 : ℝ) ≤ 1 / 2) (by norm_num)
  have hr := test_integrable hf (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) le_rfl
  rw [← integral_add_adjacent_intervals (hl.trans hm) hr,
    ← integral_add_adjacent_intervals hl hm]
  linarith only [left_test hf, middle_test hf, right_test hf hcap]

theorem quantile_gap (hf : MonotoneOn f (Set.Icc 0 1)) (hz : 0 ≤ f (1 / 5))
    (havg : (∫ u : ℝ in 0..1, f u) = 1)
    (hcap : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1, f u ≤ cap u) :
    (∫ u : ℝ in 0..1, |u - 7 / 20| * f u) ≤ (1 - 7 / 20) / 2 - 1 / 5120 := by
  have hi : IntervalIntegrable f volume 0 1 :=
    (show MonotoneOn f (Set.uIcc 0 1) by rw [Set.uIcc_of_le zero_le_one]; exact hf).intervalIntegrable
  have hh := bound_test hf hcap
  unfold test at hh
  rw [intervalIntegral.integral_sub
    (hi.continuousOn_mul (g := fun u => |u - 7 / 20|) (by fun_prop)) (hi.const_mul _),
    intervalIntegral.integral_const_mul, havg] at hh
  linarith

end Slab

end Directions
