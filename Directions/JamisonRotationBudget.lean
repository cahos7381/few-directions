module

public import Directions.Rotation.Kinetic27Conclusion

/-!
# The full half-turn forces at least 69880/45961 units of slope mass
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Kinetic Slab Trace Filter MeasureTheory Set
open scoped Topology
variable {ρ : Measure (ℝ × ℝ)} {Λ γ σ : Measure ℝ} {a x R : ℝ} {b : ℝ → ℝ}
variable [IsProbabilityMeasure ρ] [IsFiniteMeasure Λ]

theorem jamison_rotation_absolute (h : Setting ρ Λ γ R) :
    ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ σ ≪ volume ∧ ObservationBound ρ σ ∧
      69880/45961 ≤ mass σ ∧ mass σ ≤ mass Λ :=
  h.sharp_ac

theorem jamison_rotation_bound (h : Setting ρ Λ γ R) :
    69880/45961 ≤ mass Λ :=
  h.lower_bound

theorem jamison_rotation_impossible (h : Setting ρ Λ γ R) (hm : mass Λ ≤ 3801/2500) : False :=
  Kinetic.impossible h hm

end Directions
