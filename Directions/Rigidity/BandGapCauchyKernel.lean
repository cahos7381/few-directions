module

public import Directions.Rigidity.BandGapCauchyLog

/-!
# Truncated Cauchy transforms control logarithmic increments up to explicit radial errors
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {z w h a b : ℂ} {r s R A B C D δ ε : ℝ}


/-- The Cauchy transform with the open disk removed and its boundary retained. -/
def cutCauchy (z : ℂ) (r : ℝ) (w : ℂ) :=
  if r ≤ ‖z-w‖ then (z-w)⁻¹ else 0

def truncatedCauchy (μ : Measure ℂ) (z : ℂ) (r : ℝ) :=
  ∫ w, cutCauchy z r w ∂μ

theorem cut_cauchy_bound (z w : ℂ) (hr : 0 < r) : ‖cutCauchy z r w‖ ≤ r⁻¹ := by
  unfold cutCauchy
  split
  next he =>
    rw [norm_inv]
    exact one_div_le_one_div_of_le hr he |>.trans_eq (one_div _)
      |>.trans' (le_of_eq (one_div _).symm)
  next =>
    rw [norm_zero]
    exact inv_nonneg.mpr hr.le

theorem cut_cauchy_integrable (μ : Measure ℂ) [IsFiniteMeasure μ] (z : ℂ) (hr : 0 < r) :
    Integrable (cutCauchy z r) μ := by
  have hm : Measurable (cutCauchy z r) := by
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop))
      (by fun_prop) measurable_const
  exact Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ fun w =>
    cut_cauchy_bound z w hr)

theorem log_increment_bound (hh : ‖h‖ ≤ r) (hw : w ≠ z) (hw' : w ≠ z+h) :
    Real.log ‖z+h-w‖ - Real.log ‖z-w‖ ≤ ringLog z (2*r) w +
      (h * cutCauchy z r w).re + quadraticCap z r w := by
  have he : z+h-w = z-w+h := by ring
  have hn : z-w+h ≠ 0 := he ▸ sub_ne_zero.mpr hw'.symm
  rw [he,cutCauchy]
  split
  next hd =>
    have hb := log_far_bound (sub_ne_zero.mpr hw.symm) hn hh
    rw [quadraticCap,max_eq_right hd]
    linarith [ring_log_nonneg (2*r) hw]
  next hd =>
    have hb := log_near_bound (not_le.mp hd) hn hh
    rw [mul_zero,zero_re,ringLog]
    linarith [cap_nonneg z w r]

end BandGap

end Directions
