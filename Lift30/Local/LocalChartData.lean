/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalPlace
public import Lift30.Local.LocalPoint

/-!
# A chart with its pole outside the realized directions
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

attribute [local instance] pointMetric pointMeasurable pointBorel

variable {Ω K E : Type} [MeasurableSpace Ω] [Field K] [NormedField E]
    [MeasurableSpace E] [ProperSpace E] [BorelSpace E]

structure LocalChartData (F : Rank.Flow Ω) (μ : Measure Ω) (P : Ω → Rank.Profile)
    (Q D : Ω → ℤ → K × K) (φ : K →+* E) (V Y S : Ω → ℤ → E) : Prop where
  horizontal : LocalHorizontal F μ V
  measurableY : ∀ i, Measurable (fun ω => Y ω i)
  measurableS : ∀ j, Measurable (fun ω => S ω j)
  projective : ∀ᵐ ω ∂μ, ProjectiveClock φ (fun j => (D ω j).1) (fun j => (D ω j).2) (S ω)
  link : ∀ᵐ ω ∂μ, ∀ i l, i ≠ l →
    Y ω i-Y ω l = (V ω i-V ω l)*S ω ((P ω).grid.hit i l)
  zero : ∀ᵐ ω ∂μ, S ω 0 = 0
  spatial : ∀ k, ∀ᵐ ω ∂μ, S (F.space.move k ω) = S ω
  recenter : ∀ t, ∀ᵐ ω ∂μ, ∃ a : E, a ≠ 0 ∧
    ∀ j, S ω (t+j)-S ω t = a*S (F.time.move t ω) j
  affine : ∀ᵐ ω ∂μ, ∃ a b c d e f : E, ∀ i,
    (φ (Q ω i).1,φ (Q ω i).2) = (a*V ω i+b*Y ω i+c,d*V ω i+e*Y ω i+f)

structure LocalAction (φ : K →+* E) (ray : K × K → OnePoint E)
    (act : Projective.Matrix K → OnePoint E → OnePoint E) : Prop where
  continuous : ∀ m, Continuous (act m)
  bijective : ∀ m, Function.Bijective (act m)
  parallel : ∀ x y, x ≠ 0 → y ≠ 0 → (ray x = ray y ↔ Projective.Ray x y)
  equivariant : ∀ m x, x ≠ 0 → ray (Projective.act m x) = act m (ray x)

def LocalCharts : Prop :=
  ∀ {K E : Type} [Field K] [Countable K] [NormedField E] [MeasurableSpace E]
    [ProperSpace E] [BorelSpace E] (φ : K →+* E),
    ∃ (ray : K × K → OnePoint E) (act : Projective.Matrix K → OnePoint E → OnePoint E),
      LocalAction φ ray act ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {F : Rank.Flow Ω}
        {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Ω → Rank.Profile}
        {Q D : Ω → ℤ → K × K} {g : Ω → Projective.Matrix K} {ξ : Ω → OnePoint E},
        LocalRowLaw F μ P → LocalCoordinates F μ Q D g → Measurable ξ →
        (∀ k, ∀ᵐ ω ∂μ, ξ (F.space.move k ω) = ξ ω) →
        (∀ᵐ ω ∂μ, ξ (F.time.pos ω) = act (g ω) (ξ ω)) →
        (∀ᵐ ω ∂μ, ∀ j, ray (D ω j) ≠ ξ ω) →
        ∃ V Y S, LocalChartData F μ P Q D φ V Y S

end Directions.BandGap.Lift
