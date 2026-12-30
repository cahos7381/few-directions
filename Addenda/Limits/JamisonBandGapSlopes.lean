module

public import Directions.Rigidity.BandGapSlopesNear

/-!
# Full-scale angular tangents and near strips for any slope disintegration
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

open BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {γ : Measure ℝ} {v w r s t u β c : ℝ}

variable {μ ρ σ : Measure ℂ} {p q z : ℂ} {x y l h : ℝ}

variable {ν : Measure ℝ} {k : ℝ → ENNReal} {f : ℝ → ℝ} {I : XInterval}

variable {κ : ℂ × ℝ → Measure ℂ}

variable {F M : ℝ → ℝ}

variable {S T : Set ℝ} {U : Set ℂ}

variable {B : Set ℂ}


theorem jamison_band_slopes_diffuse [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hd : XDiffuse μ) (hn : NoReconstruction μ) (h : SlopeLaw μ γ κ) :
    ∀ᵐ u ∂μ.prod γ, NullSingletonClass (κ u) :=
  slope_diffuse hd hn h

theorem jamison_band_slopes_normal [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [IsFiniteMeasure γ] [NullSingletonClass γ] (hd : XDiffuse μ)
    (hn : NoReconstruction μ) (h : SlopeLaw μ γ κ) (ha : γ ≪ pairSlopes μ) :
    ∀ᵐ v ∂γ, ∃ p ρ, NormalFiber μ γ v p ρ :=
  slope_normal_exists hd hn h ha

theorem jamison_band_slopes_flat [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [IsFiniteMeasure γ] [NullSingletonClass γ] (hd : XDiffuse μ)
    (hn : NoReconstruction μ) (h : SlopeLaw μ γ κ) (ha : γ ≪ pairSlopes μ) :
    ∀ᵐ v ∂γ, FlatAngle γ v :=
  slope_flat hd hn h ha

theorem jamison_band_slopes_near [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [IsFiniteMeasure γ] [NullSingletonClass γ] (hd : XDiffuse μ)
    (hn : NoReconstruction μ) (h : SlopeLaw μ γ κ) (ha : γ ≪ pairSlopes μ) :
    ∀ᵐ u ∂μ.prod γ, κ u ≠ 0 → NearNegligible μ γ u.2 u.1 :=
  slope_near_product hd hn h ha

theorem jamison_band_slopes_zero [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [IsFiniteMeasure γ] [NullSingletonClass γ] (hd : XDiffuse μ)
    (hn : NoReconstruction μ) (h : SlopeLaw μ γ κ) (ha : γ ≪ pairSlopes μ)
    (hac : γ ≪ volume) : ∀ᵐ p ∂μ, ZeroLineDensity μ p :=
  slope_zero_line hd hn h ha hac

end Directions
