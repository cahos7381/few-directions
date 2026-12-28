module

public import Directions.Reduction.BandGapAngularFan

/-!
# Support points and other accumulation points as observers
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

variable {Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {C α : ℝ}
variable {P : Finset ℂ} {p q d : ℂ} {f : ℂ → ℝ} {φ : ℕ → ℕ}

/-- Sample accumulation points include support points and possibly exceptional
observers not carrying any limiting mass. -/
def Accumulates (Q : ℕ → Finset ℂ) (p : ℂ) :=
  ∀ r : ℝ, 0 < r → ∃ᶠ i in atTop, ∃ z ∈ Q i, dist z p < r

theorem live_accumulates [IsProbabilityMeasure μ] (hp : ∀ i, (Q i).Nonempty)
    (hl : EmpiricalLimit Q μ) (hz : p ∈ live μ) : Accumulates Q p := by
  intro r hr
  have hs : ∀ z ∈ ({p} : Finset ℂ), z ∈ live μ := by simpa using hz
  apply Eventually.frequently
  filter_upwards [parcel_eventually hl hp hs (lt_min zero_lt_one hr) (min_le_left _ _)] with i hi
  obtain ⟨z,hz⟩ := (hi p (mem_singleton_self _)).1
  obtain ⟨hp,hd⟩ := mem_filter.mp hz
  exact ⟨z,hp,(dist_comm z p).trans_lt (hd.trans_le (min_le_right _ _))⟩

theorem integral_sight_cont [IsFiniteMeasure μ] (hf : UnitTest f) (n : ℕ) :
    Continuous (fun p => ∫ q, sightTest f n p q ∂μ) :=
  continuous_of_dominated (bound := fun _ => 1)
    (fun p => (sight_cont_right hf n p).aestronglyMeasurable)
    (fun p => Eventually.of_forall (sight_norm hf n p)) (integrable_const _)
    (Eventually.of_forall (sight_cont_left hf n))

end BandGap

end Directions
