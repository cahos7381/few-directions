module

public import Directions.Rigidity.BandGapDifferentiateReady

/-!
# Swapping the almost-everywhere quantifiers for observer differentiation
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {γ : Measure ℝ} {v w r s t u β c : ℝ}

variable {μ ρ σ : Measure ℂ} {p q z : ℂ} {x y l h : ℝ}

variable {ν : Measure ℝ} {k : ℝ → ENNReal} {f : ℝ → ℝ} {I : XInterval}

variable {κ : ℂ × ℝ → Measure ℂ}

variable {F M : ℝ → ℝ}


theorem observer_ready_product [IsFiniteMeasure μ] [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hk : Measurable κ) (h : ∀ᵐ p ∂μ, TubeLaw μ γ p κ) :
    ∀ᵐ u ∂μ.prod γ, ObserverReady μ γ κ u := by
  rw [Measure.ae_prod_iff_ae_ae (observer_ready_measurable μ γ hk)]
  filter_upwards [h] with p hp
  filter_upwards [linear_floor_ae γ,observer_normal_ae hk hp] with v hv hq
  exact observer_ready_of_normal (floor_positive hv) hq

theorem observer_normal_product [IsFiniteMeasure μ] [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hk : Measurable κ) (h : ∀ᵐ p ∂μ, TubeLaw μ γ p κ) :
    ∀ᵐ u ∂μ.prod γ, ObserverNormal μ γ u.2 u.1 (κ u) :=
  (observer_ready_product hk h).mono fun _ => observer_normal_of_ready

theorem observer_normal_swapped [IsFiniteMeasure μ] [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hk : Measurable κ) (h : ∀ᵐ p ∂μ, TubeLaw μ γ p κ) :
    ∀ᵐ v ∂γ, ∀ᵐ p ∂μ, ObserverNormal μ γ v p (κ (p,v)) :=
  Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (observer_normal_product hk h))

end BandGap

end Directions
