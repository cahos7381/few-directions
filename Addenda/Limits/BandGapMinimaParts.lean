module

public import Addenda.Limits.BandGapMinimaNegative

/-!
# The extended potential is the genuine positive part minus the negative part
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {p z w : ℂ} {r R A c e : ℝ} {K E S : Set ℂ}


/-- Positive part of the logarithm, integrated without a finiteness convention. -/
def positiveLogMass (μ : Measure ℂ) (p : ℂ) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (Real.log (max 1 ‖p-w‖)) ∂μ

theorem positive_mass_finite [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (p : ℂ) : positiveLogMass μ p ≠ ⊤ := by
  exact (compact_max_log hk hμ one_pos p).lintegral_lt_top.ne

theorem regular_plane_parts [IsFiniteMeasure μ] (hp : LogRegular μ p) :
    planeLog μ p = (positiveLogMass μ p).toReal - (negativeLogMass μ p).toReal := by
  have hl : Integrable (fun w => Real.log (max 1 ‖p-w‖)) μ := log_max_integrable hp one_pos
  have hr := ring_log_integrable hp one_pos
  have h₁ : 0 ≤ᵐ[μ] (fun w => Real.log (max 1 ‖p-w‖)) :=
    ae_of_all _ fun _ => Real.log_nonneg (le_max_left _ _)
  have h₂ : 0 ≤ᵐ[μ] ringLog p 1 := ae_of_all _ (ring_one_nonnegative p)
  rw [positiveLogMass,negative_mass_ring hp.1,
    ← integral_eq_lintegral_of_nonneg_ae h₁ hl.aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae h₂ hr.aestronglyMeasurable,
    ← integral_sub hl hr]
  exact integral_congr_ae (ae_of_all _ fun _ => (sub_sub_cancel _ _).symm)

theorem extended_plane_parts [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (p : ℂ) :
    extendedPlaneLog μ p = if negativeLogMass μ p = ⊤ then ⊥
      else ↑((positiveLogMass μ p).toReal - (negativeLogMass μ p).toReal) := by
  by_cases h : negativeLogMass μ p = ⊤
  · rw [ite_eq_left h,extended_eq_bot]
    exact fun hp => regular_negative_finite hp h
  have hp := (negative_finite_iff hk hμ).mp h
  rw [ite_eq_right h,extended_eq_value hp,regular_plane_parts hp]

theorem extended_atom (h : μ {p} ≠ 0) : extendedPlaneLog μ p = ⊥ := by
  exact extended_eq_bot.mpr (fun hp => h hp.1)

theorem extended_atom_minimum (h : μ {p} ≠ 0) : globalMinimum μ p := by
  intro z
  rw [extended_atom h]
  exact bot_le

end BandGap

end Directions
