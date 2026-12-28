module

public import Directions.Margin.Sift27Rows
public import Directions.Reduction.BandGapCloudSharp
public import Directions.Reduction.BandGapAngularTest

/-!
# Two alternatives after deleting the exceptional rows
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

open MeasureTheory Filter Wiring Wiring.Sectors
open scoped Topology ENNReal

/-- A normalized sequence with a positive fraction of marked vertices and vanishing
angular and incidence errors. -/
structure Marked (P A : ℕ → Finset ℂ) (μ : Measure ℂ) (δ : ℕ → ℝ) : Prop where
  size : Tendsto (fun i => (P i).card) atTop atTop
  positive : ∀ i, 0 < (A i).card
  sub : ∀ i, A i ⊆ P i
  many : ∀ i, 0.01205 * (P i).card ≤ ((A i).card : ℝ)
  regular : ∀ i, Regular (P i)
  isotropic : ∀ i, Isotropic (P i)
  bounded : ∀ i, ∀ p ∈ P i, ‖p‖ ≤ 512
  ratio : ∀ i, ((lines (P i)).card : ℝ) ≤ 1.502 * (P i).card
  nochief : ∀ i, ¬ Chief (P i) 2
  slack : ∀ i, 0 < δ i
  vanish : Tendsto δ atTop (𝓝 0)
  grouped : ∀ i, Grouped (P i) (A i) (δ i)
  probability : IsProbabilityMeasure μ
  limit : EmpiricalLimit P μ
  diffuse : NullSingletonClass μ
  graph : NoReconstruction μ
  line : ∀ p d, μ (rayLine p d) = 0

/-- A retained sequence with the power law measured against its own cardinality. -/
structure Retained (Q : ℕ → Finset ℂ) (ν : Measure ℂ) (C α : ℝ) : Prop where
  size : Tendsto (fun i => (Q i).card) atTop atTop
  positive : ∀ i, 0 < (Q i).card
  regular : ∀ i, Regular (Q i)
  bounded : ∀ i, ∀ p ∈ Q i, ‖p‖ ≤ 512
  ratio : ∀ i, ((lines (Q i)).card : ℝ) ≤ 1.5204 * (Q i).card
  nochief : ∀ i, ¬ Chief (Q i) 2
  probability : IsProbabilityMeasure ν
  limit : EmpiricalLimit Q ν
  diffuse : NullSingletonClass ν
  graph : NoReconstruction ν
  line : ∀ p d, ν (rayLine p d) = 0
  cloud : Frost.Cloud atTop Q Q ν C α 512

end Directions.BandGap.Sift
