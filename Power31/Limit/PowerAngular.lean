/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Limit.PowerObservers
public import Power31.Angular.SmoothEnd
public import Power31.Angular.NoCollapseEnd
public import Power31.Angular.CoarseEnd
public import Power31.Angular.SmoothBudget

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild.Drawing

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw Wiring
open Projection (spot point point_place place_live live Wide pairs Clean pair_iff)

/-- The mesoscopic angular bound on genuine products, including ties. -/
theorem angular_budget : Polar.AngularBudget :=
  Polar.smooth_control.angularBudget Polar.no_collapse.coarseFlat

variable {D : ℕ}

theorem dual_excluded (D : ℕ) : Excluded D TwoCase :=
  fun e h t => e.exclude_dual h t angular_budget

theorem repeat_excluded (D : ℕ) : Excluded D RepeatCase :=
  fun e h t => e.exclude_repeat h t angular_budget

theorem simple_reduction (hd : 2 ≤ D)
    (hi : Excluded D SimpleBreak) : PowerChief D :=
  of_injective hd angular_budget hi

end Directions.BandGap.Lift.Rank.Wild.Drawing
