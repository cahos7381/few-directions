module

public import Directions.Rigidity.BandGapJensenBound

/-!
# Fubini and the Jensen formula for an arbitrary finite logarithmic potential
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


theorem turn_log_product [IsFiniteMeasure μ] (h : LogRegular μ z) (hr : 0 < r) :
    Integrable (Function.uncurry (turnLog z r)) (Mantle.turn.prod μ) := by
  have hm : StronglyMeasurable (Function.uncurry (turnLog z r)) := by
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry turnLog circleMap
    fun_prop
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun w => turn_log_integrable z w r),?_⟩
  have hi := (((turn_cap_integrable h hr).const_mul 2).const_mul (2*π)).sub
    ((log_max_integrable h hr).const_mul (2*π))
  have hi' := StronglyMeasurable.integral_prod_left (μ:=Mantle.turn)
    (f:=fun θ w => ‖turnLog z r θ w‖) hm.norm
  apply hi.mono' hi'.aestronglyMeasurable
  filter_upwards with w
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact turn_log_norm z w hr

def planeLog (μ : Measure ℂ) (z : ℂ) := ∫ w, Real.log ‖z-w‖ ∂μ

theorem plane_log_integrable [IsFiniteMeasure μ] (h : LogRegular μ z) (hr : 0 < r) :
    CircleIntegrable (planeLog μ) z r := by
  exact turn_integrable.mpr (turn_log_product h hr).integral_prod_left

theorem plane_log_average [IsFiniteMeasure μ] (h : LogRegular μ z) (hr : 0 < r) :
    Real.circleAverage (planeLog μ) z r = ∫ w, Real.log (max r ‖z-w‖) ∂μ := by
  rw [turn_average]
  unfold planeLog
  have he := integral_integral_swap (turn_log_product h hr)
  simp only [turn_log_integral z _ hr] at he
  rw [integral_const_mul] at he
  change (2*π)⁻¹ * (∫ θ, ∫ w, turnLog z r θ w ∂μ ∂Mantle.turn) = _
  rw [he,inv_mul_cancel_left₀ (by positivity)]

end BandGap

end Directions
