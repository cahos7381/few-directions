module

public import Directions.Reduction.BandGapCloudSharp

/-!
# Reducing sharp rigidity to non-existence of normalized counterexample clouds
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

theorem sharp_cloud_of_failure (h : ¬ ∃ N, Jet.rigid_above N) :
    ∃ (Q : ℕ → Finset ℂ) (μ : Measure ℂ) (C α : ℝ), SharpCloud Q μ C α := by
  unfold Jet.rigid_above at h
  push Not at h
  choose P hg hn hm hc using fun i : ℕ => h (max i 1152000000)
  have hs : Tendsto (fun i => (P i).card) atTop atTop :=
    tendsto_atTop_mono (f := fun i : ℕ => i)
      (fun i => (le_max_left i _).trans (hn i)) tendsto_id
  exact sharp_cloud_of_counter hg hs hm hc (fun i => (le_max_right _ _).trans (hn i))

/-- The asymptotic rigidity problem is equivalent to excluding the compact
normalized clouds. This does not yet prove their non-existence. -/
theorem sharp_cloud_reduction :
    (∃ N, Jet.rigid_above N) ↔
      ¬ ∃ (Q : ℕ → Finset ℂ) (μ : Measure ℂ) (C α : ℝ), SharpCloud Q μ C α := by
  constructor
  · rintro ⟨N,hN⟩ ⟨Q,μ,C,α,h⟩
    obtain ⟨i,hi⟩ := (h.cloud.size.eventually (eventually_ge_atTop N)).exists
    exact h.outside i (hN _ (h.regular i).gen hi (h.sharp i))
  exact fun h => by_contra fun h' => h (sharp_cloud_of_failure h')

end BandGap

end Directions
