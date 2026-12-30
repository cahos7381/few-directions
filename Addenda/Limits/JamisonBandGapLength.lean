module

public import Directions.Rigidity.BandGapLengthReduction

/-!
# No positive-mass set of sigma-finite length, including projected local residuals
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


variable {ν ω η ξ : Measure ℂ} {S T : Set ℂ} {v : ℂ} {t : ℝ≥0∞}

theorem jamison_band_length_sigma [IsFiniteMeasure μ] [NullSingletonClass μ]
    (h : ∀ᵐ p ∂μ, ZeroLineDensity μ p)
    [SigmaFinite ((μH[1] : Measure ℂ).restrict S)] : μ S = 0 :=
  hausdorff_sigma_null h

theorem jamison_band_length_sharp (h : SharpCloud Q μ C α) (ha : AngularControl Q μ Λ) :
    LengthDiffuse μ :=
  sharp_length h ha

theorem jamison_band_length_cut (h : SharpCloud Q μ C α) (ha : AngularControl Q μ Λ)
    (hv : v.im ≠ 0) (hn : ν ≤ t • μ) (S T : Set ℂ) :
    LengthDiffuse (((ν.restrict S).map (Plex.project v)).restrict T) :=
  sharp_length_cut h ha hv hn S T

theorem jamison_band_length_singular (h : LengthDiffuse ω) (hc : LengthCarried ν) :
    ω ⟂ₘ ν :=
  diffuse_singular_carried h hc

theorem jamison_band_length_residual_zero (h : LengthDiffuse μ) (hv : v.im ≠ 0)
    (hn : ν ≤ t • μ) (ξ : Measure ℂ) (T : Set ℂ)
    (hc : LengthCarried η) (ha : ((ν - ξ).map (Plex.project v)).restrict T ≪ η) :
    ((ν - ξ).map (Plex.project v)).restrict T = 0 :=
  length_residual_zero h hv hn ξ T hc ha

theorem jamison_band_length_affine (hg : ∀ i, General (Q i))
    (hsize : Tendsto (fun i => (Q i).card) atTop atTop)
    (hc : ∀ᶠ i in atTop, ¬ Chief (Q i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (Q i)).card : ℝ) ≤ (3/2 + η) * (Q i).card) :
    ∃ (φ : ℕ → ℕ) (F : ℕ → PlaneMap) (μ Λ : Measure ℂ) (C α : ℝ)
        (κ : ℂ × ℝ → Measure ℂ),
      AffineCloud Q φ F μ C α ∧ AngularControl (moved Q φ F) μ Λ ∧
        SlopeControl μ (activeSlopes μ Λ) κ ∧ AngularAbsolute μ Λ ∧ LengthDiffuse μ :=
  affine_length_extract hg hsize hc hm

theorem jamison_band_length_reduction :
    (∃ N, Jet.rigid_above N) ↔
      ¬ ∃ (W : ℕ → Finset ℂ) (μ Λ : Measure ℂ) (C α : ℝ)
        (κ : ℂ × ℝ → Measure ℂ), SharpCloud W μ C α ∧ AngularControl W μ Λ ∧
        SlopeControl μ (activeSlopes μ Λ) κ ∧ AngularAbsolute μ Λ ∧ LengthDiffuse μ :=
  sharp_length_reduction

end Directions
