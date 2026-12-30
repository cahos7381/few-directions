/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.DrawingLocal
public import Lift30.Local.LocalPlaceLimits

/-!
# A single remaining local-place statement implies geometric exclusion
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


theorem of_places (h : LocalPlaces) : AllLocal := by
  intro _ _ _ _ _ hr
  exact h.limits hr

end Drawing

end Directions.BandGap.Lift.Rank

