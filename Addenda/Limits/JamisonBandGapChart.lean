module

public import Directions.Rigidity.BandGapChartExtract

/-!
# Sharp cloud reduction through full-scale angle tangents and negligible near targets
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

open BandGap

open MeasureTheory Filter
open scoped Topology ENNReal
open Wiring Wiring.Sectors

variable {Q : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {C α B : ℝ}
variable {γ : Measure ℝ} {κ : ℂ × ℝ → Measure ℂ} {p : ℂ}
variable {φ : ℕ → ℕ} {F : ℕ → PlaneMap}


theorem jamison_band_chart_active (h : AngularControl Q μ Λ) :
    (activeSlopes μ Λ).map wrap = active μ Λ :=
  wrap_active h

theorem jamison_band_chart_control (h : SharpCloud Q μ C α) (ha : AngularControl Q μ Λ) :
    ∃ κ, SlopeControl μ (activeSlopes μ Λ) κ :=
  sharp_slope_control h ha

theorem jamison_band_chart_flat (h : SharpCloud Q μ C α) (ha : AngularControl Q μ Λ) :
    ∀ᵐ v ∂activeSlopes μ Λ, FlatAngle (activeSlopes μ Λ) v := by
  obtain ⟨κ,hκ⟩ := sharp_slope_control h ha
  exact hκ.flat

theorem jamison_band_chart_near (h : SharpCloud Q μ C α) (ha : AngularControl Q μ Λ) :
    ∀ᵐ p ∂μ, ∀ᵐ v ∂μ.map (slope p), NearNegligible μ (activeSlopes μ Λ) v p := by
  obtain ⟨κ,hκ⟩ := sharp_slope_control h ha
  have := h.probability
  have := h.diffuse
  have := hκ.finite
  have := hκ.diffuse
  exact slope_near_ae (x_diffuse_of_ray_null h.line) h.graph hκ.law hκ.ac

theorem jamison_band_chart_affine(hg : ∀ i, General (Q i))
    (hsize : Tendsto (fun i => (Q i).card) atTop atTop)
    (hc : ∀ᶠ i in atTop, ¬ Chief (Q i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (Q i)).card : ℝ) ≤ (3/2 + η) * (Q i).card) :
    ∃ (φ : ℕ → ℕ) (F : ℕ → PlaneMap) (μ Λ : Measure ℂ) (C α : ℝ)
        (κ : ℂ × ℝ → Measure ℂ),
      AffineCloud Q φ F μ C α ∧ AngularControl (moved Q φ F) μ Λ ∧
        SlopeControl μ (activeSlopes μ Λ) κ :=
  affine_slopes hg hsize hc hm

theorem jamison_band_chart_reduction:
    (∃ N, Jet.rigid_above N) ↔
      ¬ ∃ (W : ℕ → Finset ℂ) (μ Λ : Measure ℂ) (C α : ℝ)
        (κ : ℂ × ℝ → Measure ℂ), SharpCloud W μ C α ∧ AngularControl W μ Λ ∧
        SlopeControl μ (activeSlopes μ Λ) κ :=
  sharp_slope_reduction

end Directions
