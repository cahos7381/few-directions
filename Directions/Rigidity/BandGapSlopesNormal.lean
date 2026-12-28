module

public import Directions.Rigidity.BandGapSlopesMarginal

/-!
# The existence of a normal fiber and the full-scale flat angle theorem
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

variable {S T : Set ℝ} {U : Set ℂ}

variable {B : Set ℂ}


theorem slope_normal_fiber [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [IsFiniteMeasure γ] [NullSingletonClass γ] (hd : XDiffuse μ)
    (hn : NoReconstruction μ) (h : SlopeLaw μ γ κ) :
    ∀ᵐ u ∂μ.prod γ, κ u ≠ 0 → NormalFiber μ γ u.2 u.1 (κ u) := by
  filter_upwards [slope_observer_ready h,slope_diffuse hd hn h,
    slope_on_line hd h,slope_ready_target h] with u hu ha hl ht hne
  refine ⟨hne,h.finite u,ha,observer_normal_of_ready (u:=u) hu,?_⟩
  filter_upwards [hl,ht] with q hq hh
  exact ⟨hq,κ (q,u.2),observer_normal_of_ready (u:=(q,u.2)) hh⟩

theorem slope_normal_exists [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [IsFiniteMeasure γ] [NullSingletonClass γ] (hd : XDiffuse μ)
    (hn : NoReconstruction μ) (h : SlopeLaw μ γ κ) (ha : γ ≪ pairSlopes μ) :
    ∀ᵐ v ∂γ, ∃ p ρ, NormalFiber μ γ v p ρ := by
  have h₁ := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (slope_normal_fiber hd hn h))
  filter_upwards [h₁,slope_mass_ne h ha] with v hv hm
  by_contra! he
  apply hm
  unfold slopeMass
  rw [← lintegral_zero (μ:=μ)]
  refine lintegral_congr_ae ?_
  filter_upwards [hv] with p hp
  have hz : κ (p,v) = 0 := by_contra fun hne => he p _ (hp hne)
  simp [hz]

theorem slope_flat [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [IsFiniteMeasure γ] [NullSingletonClass γ] (hd : XDiffuse μ)
    (hn : NoReconstruction μ) (h : SlopeLaw μ γ κ) (ha : γ ≪ pairSlopes μ) :
    ∀ᵐ v ∂γ, FlatAngle γ v :=
  normal_fibers_flat (slope_normal_exists hd hn h ha)

end BandGap

end Directions
