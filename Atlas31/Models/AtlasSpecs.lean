/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Models.AtlasRational
public import Atlas31.Models.AtlasExtras
public import Atlas31.Models.AtlasSingles
public import Atlas31.Repeated.SmallAtlas

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Atlas

/-- Proposed symmetric representatives, in four groups of sizes 65, 26, 7, 12. -/
def specs : List Spec := rational ++ extras ++ singles ++ repeated

theorem specs_length : specs.length = 110 := rfl

def catalogue := specs.map model

theorem catalogue_length : catalogue.length = 110 := by
  rw [catalogue,List.length_map,specs_length]

end Atlas

end Directions.Critical
