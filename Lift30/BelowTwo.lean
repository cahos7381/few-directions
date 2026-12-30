/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.DrawingPlaces
public import Lift30.Local.LocalPlaces
public import Lift30.Local.LocalPoleData
public import Lift30.Flows.PassagePairing

/-!
# Combining all local-place alternatives for bounded collinearities
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift


open Rank

theorem all_places : LocalPlaces :=
  localPlaces localCharts (fun E _ _ _ _ => Passage.pairing E)

theorem no_rows : Drawing.NoRows := (Drawing.of_places all_places).noRows

end Directions.BandGap.Lift

