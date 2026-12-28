module

public import Directions.Rigidity.BandGapCauchyKernel

/-!
# The radial bounds give the first variation of the logarithmic potential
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


theorem potential_increment_bound [IsFiniteMeasure μ] (hr : 0 < r) (hh : ‖h‖ ≤ r)
    (hz : LogRegular μ z) (hz' : LogRegular μ (z+h)) :
    planeLog μ (z+h) - planeLog μ z ≤ (∫ w, ringLog z (2*r) w ∂μ) +
      (h * truncatedCauchy μ z r).re + quadraticTail μ z r := by
  have h₁ := ring_log_integrable hz (show 0 < 2*r by positivity)
  have h₂ := (cut_cauchy_integrable μ z hr).const_mul h
  have h₃ := cap_integrable μ z hr
  have he : (∫ w, (h * cutCauchy z r w).re ∂μ) = (h * truncatedCauchy μ z r).re := by
    have ha := integral_re h₂
    rw [integral_const_mul] at ha
    exact ha
  have hi : Integrable (fun w => (h * cutCauchy z r w).re) μ := h₂.re
  have hu : Integrable (fun w => ringLog z (2*r) w + (h * cutCauchy z r w).re) μ := h₁.add hi
  unfold planeLog quadraticTail
  rw [← he,← integral_sub hz'.2 hz.2,← integral_add h₁ hi,← integral_add hu h₃]
  refine integral_mono_ae (hz'.2.sub hz.2) (hu.add h₃) ?_
  filter_upwards [log_regular_ae hz,log_regular_ae hz'] with w hw hw'
  exact log_increment_bound hh hw hw'

end BandGap

end Directions
