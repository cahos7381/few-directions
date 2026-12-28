module

public import Directions.Reduction.BandGapCloudCounter

/-!
# An ambient logarithmic cloud under the strict three-halves threshold
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

open Wiring Wiring.Sectors

variable {P : ℕ → Finset ℂ} {S : Finset ℂ} {K : Set ℂ} {B : ℝ}

/-- A normalized sequence of counterexamples in the original strict regime.
The first cardinality bound makes the finite large-sample reductions available
at every index. -/
structure SharpCloud (Q : ℕ → Finset ℂ) (μ : Measure ℂ) (C α : ℝ) : Prop where
  large : ∀ i, 1152000000 ≤ (Q i).card
  regular : ∀ i, Regular (Q i)
  isotropic : ∀ i, Isotropic (Q i)
  bounded : ∀ i, ∀ p ∈ Q i, ‖p‖ ≤ 512
  sharp : ∀ i, 2 * (lines (Q i)).card + 3 < 3 * (Q i).card
  outside : ∀ i, ¬ Jet.fits (Q i)
  nochief : ∀ i, ¬ Chief (Q i) 2
  probability : IsProbabilityMeasure μ
  limit : EmpiricalLimit Q μ
  diffuse : NullSingletonClass μ
  graph : NoReconstruction μ
  line : ∀ p d, μ (rayLine p d) = 0
  secants : ∀ᵐ p ∂μ, p ∈ live μ ∧ TwoLimits (live μ) p
  cloud : Frost.Cloud atTop Q Q μ C α 512

theorem sharp_cloud_of_counter (hg : ∀ i, General (P i))
    (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hm : ∀ i, 2 * (lines (P i)).card + 3 < 3 * (P i).card)
    (hc : ∀ i, ¬ Jet.fits (P i)) (hn : ∀ i, 1152000000 ≤ (P i).card) :
    ∃ (Q : ℕ → Finset ℂ) (μ : Measure ℂ) (C α : ℝ), SharpCloud Q μ C α := by
  obtain ⟨φ,F,μ,C,α,h⟩ := counter_cloud hg hsize hm hc
  refine ⟨moved P φ F,μ,C,α,?_,h.regular,h.isotropic,h.bounded,?_,?_,h.nochief,
    h.probability,h.limit,h.diffuse,h.graph,h.line,h.secants,h.cloud⟩
  · intro i
    rw [moved_card]
    exact hn (φ i)
  · intro i
    rw [moved_lines,moved_card]
    exact hm (φ i)
  exact fun i hi => hc (φ i) (affine_fits (F i) hi)

end BandGap

end Directions
