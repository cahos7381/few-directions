module

public import Directions.Rigidity.BandGapOuterBox

/-!
# Total integrals for fixed-width and distance-normalized windows
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {γ β ν : Measure ℝ} {v w r s t u c d D ε K : ℝ}
variable {G : Set ℝ} {R H : ℝ → ℝ}


theorem box_mass_integral (γ : Measure ℝ) [IsFiniteMeasure γ]
    (hr : Measurable R) (hh : Measurable H) :
    (∫⁻ v, boxMass γ R H v ∂volume) =
      ∫⁻ w, ENNReal.ofReal (H w) * ENNReal.ofReal (2*R w) ∂γ := by
  unfold boxMass
  rw [lintegral_lintegral_swap (box_weight_measurable hr hh).aemeasurable]
  exact lintegral_congr fun w => box_weight_integral R H w

theorem const_window_integral (γ : Measure ℝ) [IsFiniteMeasure γ] (r : ℝ) :
    (∫⁻ v, γ (closedBall v r) ∂volume) =
      ENNReal.ofReal (2*r) * γ Set.univ := by
  simp_rw [← box_mass_const]
  rw [box_mass_integral γ measurable_const measurable_const]
  simp only [ENNReal.ofReal_one,one_mul,lintegral_const]

theorem normalized_window_integral (γ : Measure ℝ) [IsFiniteMeasure γ]
    (hr : Measurable R) (hp : ∀ w, 0 ≤ R w) :
    (∫⁻ v, boxMass γ R (fun w => (R w)⁻¹) v ∂volume) ≤
      ENNReal.ofReal 2 * γ Set.univ := by
  rw [box_mass_integral γ hr (show Measurable (fun w => (R w)⁻¹) from hr.inv),← lintegral_const]
  refine lintegral_mono fun w => ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (hp w))]
  rcases (hp w).eq_or_lt with hz|hw
  · simp [← hz]
  rw [show (R w)⁻¹*(2*R w) = 2 by field_simp]

end BandGap

end Directions
