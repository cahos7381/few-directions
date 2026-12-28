module

public import Directions.Reduction.BandGapAngularExtract

/-!
# Direction laws, active measures and normalized sequences for sharp rigidity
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

variable {Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {C α : ℝ}
variable {P : Finset ℂ} {p q d : ℂ} {f : ℂ → ℝ} {φ : ℕ → ℕ}

/-- Direction compactness alone, without general position. -/
theorem jamison_band_direction_law (hs : Tendsto (fun i => (Q i).card) atTop atTop)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (Q i)).card : ℝ) ≤ (3/2 + η) * (Q i).card) :
    ∃ (φ : ℕ → ℕ) (Λ : Measure ℂ), StrictMono φ ∧ DirectionLaw (Q ∘ φ) Λ :=
  BandGap.direction_subsequence hs hm

/-- The unnormalized limit controls the view from any sample accumulation point. -/
theorem jamison_band_visible [IsProbabilityMeasure μ] [NullSingletonClass μ] {B : ℝ}
    (h : Frost.Cloud atTop Q Q μ C α B) (hg : ∀ i, General (Q i))
    (hl : DirectionLaw Q Λ) (hp : Accumulates Q p) : visible μ p ≤ Λ :=
  BandGap.visible_bound h hg hl hp

/-- Removing the singular part still dominates every support observer. -/
theorem jamison_band_active [IsProbabilityMeasure μ] [NullSingletonClass μ] [IsFiniteMeasure Λ]
    (h : ∀ p ∈ live μ, visible μ p ≤ Λ) :
    pairAngles μ ≤ active μ Λ ∧ active μ Λ ≪ pairAngles μ ∧
      active μ Λ ≤ Λ ∧ ∀ p ∈ live μ, visible μ p ≤ active μ Λ :=
  ⟨BandGap.active_pair h,BandGap.active_ac _ _,BandGap.active_le,BandGap.active_visibility h⟩

/-- Joint limits for a generic sequence at the asymptotic threshold. -/
theorem jamison_band_affine_angular (hg : ∀ i, General (Q i))
    (hsize : Tendsto (fun i => (Q i).card) atTop atTop)
    (hc : ∀ᶠ i in atTop, ¬ Chief (Q i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (Q i)).card : ℝ) ≤ (3/2 + η) * (Q i).card) :
    ∃ (φ : ℕ → ℕ) (F : ℕ → PlaneMap) (μ Λ : Measure ℂ) (C α : ℝ),
      AffineCloud Q φ F μ C α ∧ AngularControl (moved Q φ F) μ Λ :=
  BandGap.affine_angular hg hsize hc hm

/-- Joint limits preserve all sharp-cloud properties on the chosen subsequence. -/
theorem jamison_band_sharp_angular (h : SharpCloud Q μ C α) :
    ∃ (φ : ℕ → ℕ) (Λ : Measure ℂ), StrictMono φ ∧
      SharpCloud (Q ∘ φ) μ C α ∧ AngularControl (Q ∘ φ) μ Λ :=
  BandGap.sharp_angular_subsequence h

/-- The original asymptotic statement is equivalent to excluding normalized
counterexample sequences with a common point and direction limit. -/
theorem jamison_band_angular_reduction :
    (∃ N, Jet.rigid_above N) ↔
      ¬ ∃ (W : ℕ → Finset ℂ) (μ Λ : Measure ℂ) (C α : ℝ),
          SharpCloud W μ C α ∧ AngularControl W μ Λ :=
  BandGap.sharp_angular_reduction

end Directions
