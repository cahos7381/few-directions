module

public import Addenda.Asymptotics.Escape28Screen

/-!
# The moving-cut input alone cannot force a budget of five thirds

The quadratic disk law is a continuous witness. It is not asserted to be a
limit of finite point configurations with the same direction ratio.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Real
open scoped ENNReal

namespace Directions

open Slab Trace Kinetic BandGap.Escape28.Radial

theorem jamison_escape_disk : Setting (plane 0) angles angles 1 := by
  refine ⟨zero_le_one,horizontal _,vertical,axis_null,line_null,angles_ac,le_rfl,
    observation _,?_,?_,?_⟩
  · intro a
    rw [shifted_plane]
    exact screen _
  · intro a
    rw [shifted_plane]
    exact observation _
  intro a
  rw [shifted_plane]
  exact cut_input _

/-- A plane probability with density 2 |p|² / π on the unit disk satisfies
every component of Setting with a single absolutely continuous direction
law of total mass 83/50, strictly below 5/3. -/
theorem jamison_escape_countermodel :
    ∃ (ρ : Measure (ℝ × ℝ)) (Λ : Measure ℝ), IsProbabilityMeasure ρ ∧ IsFiniteMeasure Λ ∧
      ρ ≪ volume ∧ Λ ≪ volume ∧ Setting ρ Λ Λ 1 ∧ Slab.mass Λ = 83/50 ∧ Slab.mass Λ < 5/3 :=
  ⟨plane 0,angles,probability,finite_angles,planar_ac 0,angles_ac,jamison_escape_disk,
    angle_mass,by rw [angle_mass]; norm_num⟩

theorem jamison_escape_not_five_thirds :
    ¬ (∀ (ρ : Measure (ℝ × ℝ)) [IsProbabilityMeasure ρ] (Λ γ : Measure ℝ)
      [IsFiniteMeasure Λ] [IsFiniteMeasure γ] (B : ℝ), Setting ρ Λ γ B → 5/3 ≤ Slab.mass Λ) := by
  intro h
  have he := h _ _ _ _ jamison_escape_disk
  rw [angle_mass] at he
  norm_num at he

end Directions
