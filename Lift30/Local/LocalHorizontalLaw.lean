/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalRowLaw

/-!
# Diffuse empirical distribution of a horizontal coordinate
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

open Directions.LatticeGap

def LocalHorizontalLaw {Ω E : Type*} [MeasurableSpace Ω] [NormedField E]
    [MeasurableSpace E] [ProperSpace E] [BorelSpace E] (μ : Measure Ω)
    (V : Ω → ℤ → E) : Prop :=
  ∃ η : Ω → ProbabilityMeasure E, Measurable (fun ω => (η ω : Measure E)) ∧
    ∀ᵐ ω ∂μ, Tendsto (rankLaw (V ω)) atTop (𝓝 (η ω)) ∧
      ∀ y : E, ∀ᵐ z ∂(η ω : Measure E), z ≠ y

end Directions.BandGap.Lift
