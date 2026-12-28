module

public import Directions.Rigidity.BandGapDifferentiateWeight

/-!
# Conditional horizontal interval laws give normal observers in almost every direction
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


def TubeLaw (μ : Measure ℂ) (γ : Measure ℝ) (p : ℂ) (κ : ℂ × ℝ → Measure ℂ) :=
  ∀ I, tubeSlopes μ p I = γ.withDensity (fun v => κ (p,v) (xTube I))

theorem tube_kernel_measurable (hk : Measurable κ) (I : XInterval) :
    Measurable (fun u => κ u (xTube I)) :=
  (Measure.measurable_coe (x_tube_measurable I)).comp hk

theorem observer_normal_ae [IsFiniteMeasure μ] [IsFiniteMeasure γ]
    (hk : Measurable κ) (h : TubeLaw μ γ p κ) :
    ∀ᵐ v ∂γ, ObserverNormal μ γ v p (κ (p,v)) := by
  unfold ObserverNormal
  refine ae_all_iff.mpr fun I => ?_
  have hm : Measurable (fun v => κ (p,v) (xTube I)) :=
    (tube_kernel_measurable hk I).comp (measurable_const.prodMk measurable_id)
  have : IsFiniteMeasure (tubeSlopes μ p I) := by unfold tubeSlopes; infer_instance
  filter_upwards [weighted_side_density hm (h I)] with v hv
  rw [observer_side]
  exact hv

end BandGap

end Directions
