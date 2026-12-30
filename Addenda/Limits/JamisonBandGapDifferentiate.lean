module

public import Directions.Rigidity.BandGapDifferentiateProduct

/-!
# Signed angular differentiation for almost every observer in almost every direction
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


theorem jamison_band_integral_side_density [IsFiniteMeasure γ] (hf : Integrable f γ) :
    ∀ᵐ v ∂γ, SideDensity γ v
      (fun i r => ∫ x in halfInterval v i r, f x ∂γ) (f v) :=
  integral_side_density hf

theorem jamison_band_observer_normal [IsFiniteMeasure μ] [IsFiniteMeasure γ]
    (hk : Measurable κ) (h : TubeLaw μ γ p κ) :
    ∀ᵐ v ∂γ, ObserverNormal μ γ v p (κ (p,v)) :=
  observer_normal_ae hk h

theorem jamison_band_observer_product [IsFiniteMeasure μ] [IsFiniteMeasure γ]
    [NullSingletonClass γ] (hk : Measurable κ) (h : ∀ᵐ p ∂μ, TubeLaw μ γ p κ) :
    ∀ᵐ u ∂μ.prod γ, ObserverNormal μ γ u.2 u.1 (κ u) :=
  observer_normal_product hk h

theorem jamison_band_observer_swapped [IsFiniteMeasure μ] [IsFiniteMeasure γ]
    [NullSingletonClass γ] (hk : Measurable κ) (h : ∀ᵐ p ∂μ, TubeLaw μ γ p κ) :
    ∀ᵐ v ∂γ, ∀ᵐ p ∂μ, ObserverNormal μ γ v p (κ (p,v)) :=
  observer_normal_swapped hk h

end Directions
