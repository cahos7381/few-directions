module

public import Directions.Rigidity.BandGapQuantileExistence

/-!
# Full-scale angular tangents from reconstruction failure and observer domination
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

variable {L : ℝ} {κ : ℂ × ℝ → Measure ℂ}


theorem jamison_band_quantile_law [IsFiniteMeasure μ] [IsFiniteMeasure γ]
    (hd : XDiffuse μ) (hb : ∀ᵐ q ∂μ, L ≤ q.re)
    (h : ∀ᵐ p ∂μ, μ.map (slope p) ≤ γ) :
    ∃ κ, SlopeLaw μ γ κ ∧ ∀ u, κ u Set.univ ≤ 1 :=
  slope_law_exists hd hb h

theorem jamison_band_quantile_flat [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [IsFiniteMeasure γ] [NullSingletonClass γ] (hd : XDiffuse μ)
    (hn : NoReconstruction μ) (hb : ∀ᵐ q ∂μ, L ≤ q.re)
    (h : ∀ᵐ p ∂μ, μ.map (slope p) ≤ γ) (ha : γ ≪ pairSlopes μ) :
    ∀ᵐ v ∂γ, FlatAngle γ v :=
  slope_law_flat hd hn hb h ha

theorem jamison_band_quantile_near [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [IsFiniteMeasure γ] [NullSingletonClass γ] (hd : XDiffuse μ)
    (hn : NoReconstruction μ) (hb : ∀ᵐ q ∂μ, L ≤ q.re)
    (h : ∀ᵐ p ∂μ, μ.map (slope p) ≤ γ) (ha : γ ≪ pairSlopes μ) :
    ∀ᵐ p ∂μ, ∀ᵐ v ∂μ.map (slope p), NearNegligible μ γ v p := by
  obtain ⟨κ,hκ,_⟩ := slope_law_exists hd hb h
  exact slope_near_ae hd hn hκ ha

theorem jamison_band_quantile_zero [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [IsFiniteMeasure γ] [NullSingletonClass γ] (hd : XDiffuse μ)
    (hn : NoReconstruction μ) (hb : ∀ᵐ q ∂μ, L ≤ q.re)
    (h : ∀ᵐ p ∂μ, μ.map (slope p) ≤ γ) (ha : γ ≪ pairSlopes μ)
    (hac : γ ≪ volume) : ∀ᵐ p ∂μ, ZeroLineDensity μ p := by
  obtain ⟨κ,hκ,_⟩ := slope_law_exists hd hb h
  exact slope_zero_line hd hn hκ ha hac

end Directions
