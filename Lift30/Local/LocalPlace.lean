/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalRowLaw
public import Lift30.Local.LocalCoordinates
public import Lift30.Ranks.RatioPlaces

/-!
# The two local conclusions before passage to specific arithmetic places
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

open Directions.LatticeGap

variable {K E : Type} [Field K] [NormedField E] [MeasurableSpace E]
    [ProperSpace E] [BorelSpace E]

def LocalResult (p : Rank.Profile) (Q D : ℤ → K × K) (φ : K →+* E) : Prop :=
  (∃ ν : ProbabilityMeasure (E × E),
    Tendsto (rankLaw (fun i => (φ (Q i).1,φ (Q i).2))) atTop (𝓝 ν)) ∨
  ∃ (η : Measure (ℝ × E)) (_ : IsProbabilityMeasure η) (V Y d : ℤ → E),
    Tail.ScaleLaw η ∧ (∀ i, (p.V i,V i) ∈ fullPoints η) ∧
    ProjectiveClock φ (fun j => (D j).1) (fun j => (D j).2) d ∧
    ∀ i l, i ≠ l → Y i-Y l = (V i-V l)*d (p.grid.hit i l)

def LocalPlaces : Prop :=
  ∀ {Ω K E : Type} [MeasurableSpace Ω] [Field K] [Countable K]
    [NormedField E] [MeasurableSpace E] [ProperSpace E] [BorelSpace E]
    {F : Rank.Flow Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Ω → Rank.Profile} {Q D : Ω → ℤ → K × K} {g : Ω → Projective.Matrix K},
    LocalRowLaw F μ P → LocalCoordinates F μ Q D g → ∀ φ : K →+* E,
      ∀ᵐ ω ∂μ, LocalResult (P ω) (Q ω) (D ω) φ

end Directions.BandGap.Lift
