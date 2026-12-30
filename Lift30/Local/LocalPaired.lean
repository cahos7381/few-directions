/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalRowLaw
public import Lift30.Local.LocalMoving

/-!
# Stationary marks and the deterministic comparison at one sample
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

open Directions.LatticeGap

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedField E] [MeasurableSpace E]

structure StableHorizontal (F : Rank.Flow Ω) (μ : Measure Ω) (V : Ω → ℤ → E) : Prop where
  measurable : ∀ i, Measurable (fun ω => V ω i)
  injective : ∀ᵐ ω ∂μ, Function.Injective (V ω)
  shift : ∀ t k, ∀ᵐ ω ∂μ, ∀ i, V (F.root ω t k) (F.relabel ω t k i) = V ω i

def LocalPaired [ProperSpace E] [BorelSpace E]
    (p : Rank.Profile) (V Y : ℤ → E) (N : ℕ → ℕ) : Prop :=
  ∃ (s : ℕ → ℕ), StrictMono s ∧ ∃ (η : ProbabilityMeasure (ℝ × E))
      (r : CrossingRow) (q : r.Schedule) (c : ℕ → ℝ × E),
    DenseRange c ∧ r.v = p.V ∧ (∀ i k, i ≠ k → r.label i k = p.grid.hit i k) ∧
    ComparisonSample c (η : Measure (ℝ × E)) atTop (N ∘ s) r q V Y (fun _ => 0) ∧
    (∀ᵐ z ∂(η : Measure (ℝ × E)), |z.1| ≤ 1) ∧
    AtomlessAxis (η : Measure (ℝ × E)) ∧ (∀ y : E, ∀ᵐ z ∂(η : Measure (ℝ × E)), z.2 ≠ y) ∧
    (∀ i, (p.V i,V i) ∈ fullPoints (η : Measure (ℝ × E))) ∧
    Tendsto (rankLaw (fun i => (p.V i,V i))) atTop (𝓝 η)

def LocalPairing (E : Type*) [NormedField E] [MeasurableSpace E] [ProperSpace E]
    [BorelSpace E] : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {F : Rank.Flow Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Ω → Rank.Profile} {V Y : Ω → ℤ → E} {N : ℕ → ℕ},
    LocalRowLaw F μ P → StableHorizontal F μ V → (∀ i, Measurable (fun ω => Y ω i)) →
    StationarySize μ (fun ω => stepSize (Y ω)) → StrictMono N → (∀ n, 0 < N n) →
    ∀ᵐ ω ∂μ, LocalPaired (P ω) (V ω) (Y ω) N

end Directions.BandGap.Lift
