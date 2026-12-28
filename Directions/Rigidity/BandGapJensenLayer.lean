module

public import Directions.Rigidity.BandGapJensenDomination
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Layer cake identifies the radial excess with the circular logarithmic gain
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


/-- Circular logarithmic gain for a point source away from the center. -/
def ringLog (z : ℂ) (r : ℝ) (w : ℂ) :=
  Real.log (max r ‖z - w‖) - Real.log ‖z - w‖

theorem ring_log_nonneg (r : ℝ) (h : w ≠ z) : 0 ≤ ringLog z r w := by
  have hh : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)
  exact sub_nonneg.mpr (Real.log_le_log hh (le_max_right _ _))

theorem ring_log_tail (hr : 0 < r) (hu : 0 < u) (h : w ≠ z) :
    u ≤ ringLog z r w ↔ w ∈ closedBall z (r * Real.exp (-u)) := by
  have hd : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)
  rw [mem_closedBall,dist_comm,dist_eq_norm,← Real.log_le_log_iff hd (by positivity),
    Real.log_mul hr.ne' (Real.exp_pos _).ne',Real.log_exp,ringLog]
  rcases le_total ‖z-w‖ r with hh|hh
  · rw [max_eq_left hh]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  · rw [max_eq_right hh]
    have h₁ := Real.log_le_log hr hh
    exact ⟨fun h => by linarith, fun h => by linarith⟩

theorem disk_excess_layer (hz : μ {z} = 0) (hr : 0 < r) :
    (∫⁻ w, ENNReal.ofReal (ringLog z r w) ∂μ) = diskExcess μ z r := by
  have h₀ : ∀ᵐ w ∂μ, w ≠ z := by
    simp only [ae_iff,not_not]
    exact hz
  have hn : 0 ≤ᵐ[μ] ringLog z r := h₀.mono fun _ hw => ring_log_nonneg r hw
  rw [lintegral_eq_lintegral_meas_le μ hn (by unfold ringLog; fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact measure_congr (h₀.mono fun _ hw => ring_log_tail hr ht hw)

end BandGap

end Directions
