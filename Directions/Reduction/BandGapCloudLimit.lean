module

public import Directions.Reduction.BandGapCloudCompact

/-!
# A normalized sequence has an empirical limit along a subsequence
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

theorem normalized_subsequence (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i)) (hg : ∀ i, General (P i))
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) :
    ∃ (φ : ℕ → ℕ) (μ : Measure ℂ), StrictMono φ ∧ IsProbabilityMeasure μ ∧
      EmpiricalLimit (P ∘ φ) μ := by
  obtain ⟨R,hR⟩ := sequence_diameter hn hg hm
  refine empirical_subsequence hp (isCompact_closedBall (0:ℂ) R) ?_
  intro i p h
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_of_diameter (hn i) (hR i) p h

end BandGap

end Directions
