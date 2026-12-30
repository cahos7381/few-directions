/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankFlowRows

/-!
# Common input for the local-place arguments
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

structure LocalRowLaw {Ω : Type*} [MeasurableSpace Ω] (F : Rank.Flow Ω)
    (μ : Measure Ω) (P : Ω → Rank.Profile) : Prop where
  stationary : F.Stationary μ
  single : ∀ᵐ ω ∂μ, F.Single ω
  represents : ∃ X R, F.Represents μ X R P
  input : ∀ᵐ ω ∂μ, Tail.RankInput (P ω).grid (P ω).V (P ω).U (P ω).T

structure LocalHorizontal {Ω E : Type*} [MeasurableSpace Ω] [NormedField E]
    [MeasurableSpace E] (F : Rank.Flow Ω) (μ : Measure Ω) (V : Ω → ℤ → E) : Prop where
  measurable : ∀ i, Measurable (fun ω => V ω i)
  injective : ∀ᵐ ω ∂μ, Function.Injective (V ω)
  shift : ∀ t k, ∀ᵐ ω ∂μ, ∃ a b : E, a ≠ 0 ∧
    ∀ i, V (F.root ω t k) (F.relabel ω t k i) = a*V ω i+b

end Directions.BandGap.Lift
