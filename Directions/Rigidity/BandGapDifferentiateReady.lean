module

public import Directions.Rigidity.BandGapDifferentiateJoint

/-!
# A measurable set of jointly normal observers and directions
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


def ObserverReady (μ : Measure ℂ) (γ : Measure ℝ) (κ : ℂ × ℝ → Measure ℂ)
    (u : ℂ × ℝ) := ∀ I : XInterval, ∀ i : Bool,
  RatioTest (fun r => observerWindow μ u.1 I u.2 i r -
    (κ u).real (xTube I)*side γ u.2 i r) (window γ u.2)

theorem observer_ready_measurable (μ : Measure ℂ) [IsFiniteMeasure μ]
    (γ : Measure ℝ) [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hk : Measurable κ) :
    MeasurableSet {u | ObserverReady μ γ κ u} := by
  unfold ObserverReady
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun I => MeasurableSet.iInter fun i =>
    ratio_test_measurable (fun r => ?_) (fun r => ?_)
  · exact (observer_measurable μ I i r).sub ((tube_kernel_measurable hk I).ennreal_toReal.mul
      ((side_measurable γ i r).comp measurable_snd))
  exact (window_measurable γ r).comp measurable_snd

theorem observer_ready_of_normal {u : ℂ × ℝ}
    (hp : WindowPositive γ u.2) (hn : ObserverNormal μ γ u.2 u.1 (κ u)) :
    ObserverReady μ γ κ u :=
  fun I i => ratio_test_of_limit hp (hn I i)

theorem observer_normal_of_ready [IsFiniteMeasure μ] [IsFiniteMeasure γ]
    [NullSingletonClass γ] {u : ℂ × ℝ} (h : ObserverReady μ γ κ u) :
    ObserverNormal μ γ u.2 u.1 (κ u) := by
  intro I i
  refine limit_of_ratio_test (fun r => ?_) (window_right γ u.2)
    (fun _ => measureReal_nonneg) (h I i)
  exact (observer_right μ u.1 I u.2 i r).sub
    ((side_right γ u.2 i r).const_mul ((κ u).real (xTube I)))

end BandGap

end Directions
