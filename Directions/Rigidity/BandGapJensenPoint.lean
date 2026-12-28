module

public import Directions.Rigidity.BandGapJensenGain
public import Directions.Rigidity.Mantle27Turn

/-!
# The point-source circular mean is the logarithm of the larger radius
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν ξ ω η : Measure ℂ} {z w v : ℂ} {D t : ℝ≥0∞}
variable {r s R a u B C : ℝ} {S T : Set ℂ}


open scoped Real
open Mantle


def turnLog (z : ℂ) (r : ℝ) (θ : ℝ) (w : ℂ) :=
  Real.log ‖circleMap z r θ - w‖

theorem turn_log_integrable (z w : ℂ) (r : ℝ) :
    Integrable (fun θ => turnLog z r θ w) Mantle.turn := by
  exact turn_integrable.mp (show CircleIntegrable (fun x => Real.log ‖x - w‖) z r by fun_prop)

theorem turn_log_average (z w : ℂ) (hr : 0 < r) :
    Real.circleAverage (fun x => Real.log ‖x - w‖) z r =
      Real.log (max r ‖z - w‖) := by
  rcases le_total ‖z-w‖ r with hh|hh
  · rw [max_eq_left hh]
    apply circleAverage_log_norm_sub_const_of_mem_closedBall
    rw [mem_closedBall,dist_comm,dist_eq_norm,abs_of_pos hr]
    exact hh
  have hn : 0 < ‖z-w‖ := hr.trans_le hh
  have ht : 1 ≤ |r⁻¹ * ‖z-w‖| := by
    rw [abs_of_nonneg (by positivity),← div_eq_inv_mul]
    exact (one_le_div hr).mpr hh
  rw [max_eq_right hh,circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne',
    Real.posLog_eq_log ht,Real.log_mul (inv_ne_zero hr.ne') hn.ne',Real.log_inv]
  ring

theorem turn_log_integral (z w : ℂ) (hr : 0 < r) :
    (∫ θ, turnLog z r θ w ∂Mantle.turn) = (2*π) * Real.log (max r ‖z-w‖) := by
  have h := turn_log_average z w hr
  rw [turn_average,← div_eq_inv_mul,div_eq_iff (by positivity),mul_comm _ (2*π)] at h
  exact h

end BandGap

end Directions
