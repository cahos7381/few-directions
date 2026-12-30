module

public import Directions.Rigidity.Mantle27Value

/-!
# Selecting heights from holomorphic functions and the real trace
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MeasureTheory Filter Set Mantle
open scoped Classical Topology
open Metric Real
variable {W V U : Set ℝ} {H : ℝ → ℝ → ℝ}
  {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {C T : ℝ}

theorem jamison_normal_selection (hb : HeightBounds H ν W C T)
    (hm : Measurable (Function.uncurry H)) (hw : MeasurableSet W)
    (hW : ∀ᵐ x : ℝ, x ∈ V → x ∈ W) (hsub : W ⊆ V) (hv : IsCompact V)
    (hu : IsOpen U) (hmarg : ∀ x ∈ U, closedBall x T ⊆ V)
    (hp : ∀ x ∈ U, ∀ t ∈ Ioo (0:ℝ) T, Pencil (heightValue μ H) x t) :
    ∀ᵐ x : ℝ, x ∈ U → ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝[>] 0) ∧
      ∀ n, 0 < h n ∧ (H x 0 - H x (h n))/(π*h n) <
        (μ.rnDeriv volume x).toReal + 1/((n:ℝ)+1) :=
  hb.select hm hw hW hsub hv hu hmarg hp

end Directions
