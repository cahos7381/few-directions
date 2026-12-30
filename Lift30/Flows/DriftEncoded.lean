/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.DriftBase
public import Lift30.Ranks.RigidityConcrete

/-!
# A normalized profile and its compact velocity and activity marks
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Function
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank.Drawing

open Paths
open _root_.Lift30.Second (Encoded)

variable {B : ℝ} {μ : Measure (State B)} [IsFiniteMeasure μ] {F : State B → Profile}

theorem LimitRows.encoded (h : LimitRows μ F) :
    ∀ᵐ x ∂μ, Encoded (readout B) (decorate x) (F x) := by
  filter_upwards [h.represents.agrees,h.base,h.speed,h.represents.normal] with x hx hb hs hn
  refine ⟨hb,?_,hs,hn⟩
  rw [hx.1]
  exact funext fun j => funext fun i => (rank_decorate x j i).symm

theorem LimitRows.profile_tick (h : LimitRows μ F) (j : ℤ) :
    ∀ᵐ x ∂μ, ∀ i, (F ((system B).root x j 0)).T i = (F x).T (j+i)-(F x).T j :=
  (h.represents.motion h.stationary j 0).mono fun _ hx => hx.1

end Directions.BandGap.Lift.Rank.Drawing

