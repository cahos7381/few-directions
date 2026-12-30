module

public import Directions.Rigidity.BandGapAbsoluteReduction

/-!
# Absolute continuity of angle laws and zero one-dimensional point density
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


variable {K : Set ℂ} {a c : ℝ}

theorem jamison_band_absolute_distant [IsProbabilityMeasure μ] [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hK : IsCompact K) (hB : ∀ p ∈ K, |p.re| ≤ B)
    (hv : ∀ p ∈ K, μ.map (slope p) ≤ γ)
    (ha : 0 < a) (hc : c ≤ 1) (hc₀ : 0 < c) (hc' : 2*B*c ≤ a)
    (hf : ∀ᵐ e ∂distantSlopes μ K a, FlatAngle γ e) :
    distantSlopes μ K a ≪ volume :=
  distant_absolute hK hB hv ha hc hc₀ hc' hf

theorem jamison_band_absolute_angle [IsProbabilityMeasure μ] [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hd : XDiffuse μ) (hK : IsCompact K) (hk : ∀ᵐ p ∂μ, p ∈ K)
    (hB : ∀ p ∈ K, |p.re| ≤ B) (hv : ∀ p ∈ K, μ.map (slope p) ≤ γ)
    (hf : ∀ᵐ e ∂γ, FlatAngle γ e)
    (ha : γ ≪ pairSlopes μ) (hp : pairSlopes μ ≤ γ) : γ ≪ volume :=
  angular_absolute hd hK hk hB hv hf ha hp

theorem jamison_band_absolute_sharp (h : SharpCloud Q μ C α) (ha : AngularControl Q μ Λ) :
    AngularAbsolute μ Λ :=
  sharp_absolute h ha

theorem jamison_band_absolute_law [IsProbabilityMeasure μ] [IsFiniteMeasure Λ]
    (h : AngularAbsolute μ Λ) (ha : Λ ≪ pairAngles μ) :
    Λ.map chart ≪ volume ∧ Λ ≪ arcLength :=
  law_absolute h ha

theorem jamison_band_absolute_affine (hg : ∀ i, General (Q i))
    (hsize : Tendsto (fun i => (Q i).card) atTop atTop)
    (hc : ∀ᶠ i in atTop, ¬ Chief (Q i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (Q i)).card : ℝ) ≤ (3/2 + η) * (Q i).card) :
    ∃ (φ : ℕ → ℕ) (F : ℕ → PlaneMap) (μ Λ : Measure ℂ) (C α : ℝ)
        (κ : ℂ × ℝ → Measure ℂ),
      AffineCloud Q φ F μ C α ∧ AngularControl (moved Q φ F) μ Λ ∧
        SlopeControl μ (activeSlopes μ Λ) κ ∧ AngularAbsolute μ Λ :=
  affine_absolute_extract hg hsize hc hm

theorem jamison_band_absolute_reduction :
    (∃ N, Jet.rigid_above N) ↔
      ¬ ∃ (W : ℕ → Finset ℂ) (μ Λ : Measure ℂ) (C α : ℝ)
        (κ : ℂ × ℝ → Measure ℂ), SharpCloud W μ C α ∧ AngularControl W μ Λ ∧
        SlopeControl μ (activeSlopes μ Λ) κ ∧ AngularAbsolute μ Λ :=
  sharp_absolute_reduction

end Directions
