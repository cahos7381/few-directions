/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LiftAffine
public import Lift30.Flows.DriftRigidity
public import Lift30.Flows.DrawingExtract
public import Lift30.Local.LocalRowLaw

/-!
# Reduction of the geometric theorem to local limits
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Topology Function Average Paths
namespace Drawing

open Projection
variable {B : ℝ}


open _root_.Lift30 (ClockRigidity)
open _root_.Lift30.Second (affine_input)
variable {μ : Measure (State B)} [IsFiniteMeasure μ] {F : State B → Profile}

theorem LimitRows.exact (h : LimitRows μ F) :
    ∀ᵐ x ∂μ, Tail.Supply (F x).grid (F x).V (F x).U (F x).T ∧
      ClockRigidity (F x).V (Tail.time (F x).grid (F x).T) (Tail.meets (F x).grid) :=
  h.rigidity (affine_input _)

theorem LimitRows.localLaw (h : LimitRows μ F) : LocalRowLaw (system B) μ F := by
  refine ⟨h.stationary,h.single,⟨_,_,h.represents⟩,?_⟩
  filter_upwards [h.rows,h.exact] with x hx he
  exact hx.1.upgrade (hx.2.layered hx.1 he.1 he.2)

def AllLocal : Prop :=
  ∀ (B : ℝ) (μ : Measure (State B)) [IsFiniteMeasure μ] [NeZero μ] (F : State B → Profile),
    LocalRowLaw (system B) μ F →
      ∀ᵐ x ∂μ, Tail.LocalLimits (F x).grid (F x).V (F x).U (F x).T

theorem AllLocal.noRows (hl : AllLocal) : NoRows := by
  intro B μ _ _ F h
  exact h.contradiction (affine_input _) (hl B μ F h.localLaw)

end Drawing

end Directions.BandGap.Lift.Rank

