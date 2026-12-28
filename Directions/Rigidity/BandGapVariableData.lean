module

public import Directions.Rigidity.BandGapVariableKernel
public import Directions.Rigidity.BandGapCauchyLimit

/-!
# Integrated soft Cauchy transform and uniform vanishing-density input
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {z w h a b x y p : ℂ} {r R A B C D δ ε d : ℝ}
variable {E : Set ℂ}


def softGradient (μ : Measure ℂ) (ε : ℝ) (E : Set ℂ) (x : ℂ) :=
  ∫ y, softCauchy (s ε E y) (x-y) ∂μ

def uniformLight (μ : Measure ℂ) (E : Set ℂ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ R : ℝ, 0 < R ∧ ∀ p ∈ E, lightUntil μ p A R

end BandGap

end Directions
