module

public import Directions.Rigidity.BandGapCauchyShell

/-!
# The near logarithmic error is bounded by the local linear density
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


theorem ring_log_integrable [IsFiniteMeasure μ] (hz : LogRegular μ z) (hr : 0 < r) :
    Integrable (ringLog z r) μ :=
  (log_max_integrable hz hr).sub hz.2

theorem light_near [IsFiniteMeasure μ] (h : lightUntil μ z A R)
    (hA : 0 ≤ A) (hr : 0 < r) (hr' : r ≤ R) :
    (∫ w, ringLog z r w ∂μ) ≤ A * r := by
  have hs := light_restrict h hA hr hr'
  have he := Frost.cutoff_control (by fun_prop) (Frost.null_singleton hs one_pos) hs one_pos hr
  rw [Real.rpow_one,div_one] at he
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=closedBall z r)]
  · exact he.2
  intro w hw
  rw [mem_closedBall,dist_eq_norm',not_le] at hw
  rw [ringLog,max_eq_right hw.le,sub_self]

end BandGap

end Directions
