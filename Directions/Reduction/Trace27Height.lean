module

public import Directions.Reduction.Trace27Cone
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Layer widths of positive logarithmic increments
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

def logWidth (z : ℝ) := (Real.sqrt (Real.exp z - 1))⁻¹

theorem logWidth_measurable : Measurable logWidth := by
  unfold logWidth
  fun_prop

theorem logWidth_pos {z : ℝ} (hz : 0 < z) : 0 < logWidth z := by
  unfold logWidth
  exact inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr hz)))

theorem logWidth_small {z : ℝ} (hz : 0 < z) : logWidth z ≤ z ^ (-(1/2:ℝ)) := by
  rw [Real.rpow_neg hz.le,← Real.sqrt_eq_rpow,logWidth]
  exact (inv_le_inv₀ (Real.sqrt_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr hz)))
    (Real.sqrt_pos.mpr hz)).mpr (Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp z]))

theorem logWidth_large {z : ℝ} (hz : 1 < z) :
    logWidth z ≤ 2 * Real.exp (-(1/2)*z) := by
  have hu : 2 ≤ Real.exp z := by linarith only [hz,Real.add_one_le_exp z]
  have hp : 0 < Real.exp z - 1 := by linarith
  rw [logWidth,show -(1/2)*z = -(z/2) by ring,Real.exp_neg,Real.exp_half,
    ← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (Real.sqrt_pos.mpr hp)
      (Real.sqrt_pos.mpr (Real.exp_pos z)),one_mul]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt hp.le]
  linarith

theorem logWidth_int : IntegrableOn logWidth (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num)]
  apply IntegrableOn.union
  · have h : IntegrableOn (fun z : ℝ => z ^ (-(1/2:ℝ))) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    apply Integrable.mono' h logWidth_measurable.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    rw [Real.norm_eq_abs,abs_of_pos (logWidth_pos hz.1)]
    exact logWidth_small hz.1
  · have h := integrableOn_exp_mul_Ioi (show -(1/2:ℝ) < 0 by norm_num) 1
    apply (Integrable.const_mul h 2).mono' logWidth_measurable.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hp : 0 < z := lt_trans zero_lt_one hz
    rw [Real.norm_eq_abs,abs_of_pos (logWidth_pos hp)]
    exact logWidth_large hz

def logScale : ℝ := ∫ z in Ioi (0:ℝ), logWidth z

theorem logScale_pos : 0 < logScale := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] logWidth := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact (logWidth_pos hz).le
  apply (integral_pos_iff_support_of_nonneg_ae hn logWidth_int).mpr
  have hi : Ioc (0:ℝ) 1 ⊆ Function.support logWidth := fun _ h => (logWidth_pos h.1).ne'
  apply lt_of_lt_of_le _ (measure_mono hi)
  rw [Measure.restrict_apply measurableSet_Ioc,inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
    Real.volume_Ioc]
  norm_num

end Trace
end Directions
