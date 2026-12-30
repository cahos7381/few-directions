/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.DriftEncoded
public import Lift30.Ranks.RigidityProfile

/-!
# Clock rigidity and supply on the original unextended population
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank.Drawing

open Paths
open _root_.Lift30 (ClockRigidity)
open _root_.Lift30.Second (AffineCriterion)

variable {B : ℝ} {μ : Measure (State B)} [IsFiniteMeasure μ] {F : State B → Profile}

theorem LimitRows.rigidity (h : LimitRows μ F) (ha : AffineCriterion (readout B)) :
    ∀ᵐ x ∂μ, Tail.Supply (F x).grid (F x).V (F x).U (F x).T ∧
      ClockRigidity (F x).V (Tail.time (F x).grid (F x).T) (Tail.meets (F x).grid) := by
  exact ha.obstruction (P:=F) (v:=fun x i => ((decorate x).2 (0,i)).1)
    h.stationary (measurable_decor h.stationary) measurable_restore restore_decorate h.encoded
    h.plots (h.rows.mono fun _ hx => hx.1) h.represents.source.ratios.clock h.profile_tick
    (fun _ _ => rfl) h.law

theorem LimitRows.contradiction [NeZero μ] (h : LimitRows μ F)
    (ha : AffineCriterion (readout B))
    (hl : ∀ᵐ x ∂μ, Tail.LocalLimits (F x).grid (F x).V (F x).U (F x).T) : False := by
  obtain ⟨x,hx,⟨hp,hb⟩,⟨hs,hr⟩,hh⟩ :=
    (h.process.obstruction_readback.and (h.rows.and ((h.rigidity ha).and hl))).exists
  exact hx _ hp hb hs hr hh

end Directions.BandGap.Lift.Rank.Drawing

