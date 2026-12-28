module

public import Directions.Rigidity.BandGapJensenLayer

/-!
# Ordinary logarithmic potentials give finite radial masses with the expected gain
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


/-- Finite ordinary logarithmic potential, excluding the convention log 0 = 0. -/
def LogRegular (μ : Measure ℂ) (z : ℂ) : Prop :=
  μ {z} = 0 ∧ Integrable (fun w => Real.log ‖z - w‖) μ

def diskGain (μ : Measure ℂ) (z : ℂ) (r : ℝ) :=
  (∫ w, Real.log (max r ‖z - w‖) ∂μ) - ∫ w, Real.log ‖z - w‖ ∂μ

theorem log_regular_ae (h : LogRegular μ z) : ∀ᵐ w ∂μ, w ≠ z := by
  simp only [ae_iff,not_not]
  exact h.1

theorem log_max_integrable [IsFiniteMeasure μ] (h : LogRegular μ z) (hr : 0 < r) :
    Integrable (fun w => Real.log (max r ‖z - w‖)) μ := by
  apply ((integrable_const (Real.log r)).sup h.2).congr
  filter_upwards [log_regular_ae h] with w hw
  change max (Real.log r) (Real.log ‖z-w‖) = Real.log (max r ‖z-w‖)
  have hd : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.symm)
  rcases le_total ‖z-w‖ r with hh|hh
  · rw [max_eq_left hh,max_eq_left (Real.log_le_log hd hh)]
  · rw [max_eq_right hh,max_eq_right (Real.log_le_log hr hh)]

theorem disk_excess_gain [IsFiniteMeasure μ] (h : LogRegular μ z) (hr : 0 < r) :
    diskExcess μ z r = ENNReal.ofReal (diskGain μ z r) := by
  have hn : 0 ≤ᵐ[μ] ringLog z r := (log_regular_ae h).mono fun _ hw => ring_log_nonneg r hw
  have hm := log_max_integrable h hr
  have hi : Integrable (ringLog z r) μ := hm.sub h.2
  rw [← disk_excess_layer h.1 hr,← ofReal_integral_eq_lintegral_ofReal hi hn,diskGain]
  simp only [ringLog, integral_sub hm h.2]

end BandGap

end Directions
