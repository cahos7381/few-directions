module

public import Directions.Rigidity.BandGapSightAbsolute

/-!
# Full-scale tangents and narrow strips from a same-line normal observer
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


theorem jamison_band_sight_between [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (hn : ρ ≠ 0) (hd : XDiffuse ρ) (hp : ObserverNormal μ γ v p ρ)
    (hq : ∀ᵐ q ∂ρ, slope p q = v ∧ ∃ σ, ObserverNormal μ γ v q σ) :
    ¬ (BetweenScales γ v).Countable :=
  sight_between_ae hn hd hp hq

theorem jamison_band_sight_flat [IsFiniteMeasure μ] [IsFiniteMeasure γ] [NullSingletonClass γ]
    (h : ∀ᵐ v ∂γ, ∃ p ρ, NormalFiber μ γ v p ρ) :
    ∀ᵐ v ∂γ, FlatAngle γ v :=
  normal_fibers_flat h

theorem jamison_band_sight_strip [IsFiniteMeasure μ] [IsFiniteMeasure γ]
    [NullSingletonClass γ] [IsFiniteMeasure σ] (hf : FlatAngle γ v)
    (hq : OnSlope p v q) (hd : XDiffuse σ) (hn : ObserverNormal μ γ v q σ) :
    NearNegligible μ γ v p :=
  near_negligible hf hq hd hn

theorem jamison_band_sight_line_density [IsFiniteMeasure μ] [IsFiniteMeasure γ]
    (hac : γ ≪ volume) (h : μ.map (slope p) ≪ γ)
    (hn : ∀ᵐ v ∂μ.map (slope p), NearNegligible μ γ v p)
    (hm : μ.map (slope p) ≠ 0) : ZeroLineDensity μ p :=
  zero_line_of_angles hac h hn hm

end Directions
