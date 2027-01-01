/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Invariant.MomentInterval

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Atlas

namespace Moment

/-! Integer parts of 100003 times (cardinality plus score). Every
strict interval assertion is verified by reduction in the kernel. -/

def tags : List ℕ := [
  917307,1114199,1113053,1116159,1113543,1115868,1113518,1112915,1312591,1310753,
  1312021,1312197,1311559,1510194,1510506,1512019,1510115,1509104,1509507,1508920,
  1509143,1709155,1708528,1710260,1708301,1709642,1708201,1709049,1707972,1709191,
  1708987,1707717,1907830,1906828,1907122,2107918,2106738,2107002,2106609,2106490,
  2106205,2307352,2306455,2306906,2306160,2305857,2305762,2306252,2505696,2505475,
  2505648,2505628,2705021,2904899,2905075,2905147,2904609,3104363,3304101,3503997,
  3503870,3703666,4503080,4703007,4902953,917796,1113889,1112754,1115632,1116668,
  1114064,1113793,1111653,1113593,1114055,1312441,1312268,1314713,1312471,1312236,
  1310870,1310798,1315039,1313885,1311039,1511420,1510104,1510114,1509684,1708801,
  1708384,914283,914490,1112189,1310455,1310576,1509358,1708187,1311372,1709495,
  1312930,1709426,1310039,1509525,1709217,1908390,1509458,1709234,1708907,3105093]

def paired : List (Spec × ℕ) := specs.zip tags

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem tags_ok : paired.all (fun u => owns u.1 u.2) = true := by decide +kernel

theorem tags_distinct : tags.Nodup := by decide +kernel

end Moment

open Moment in
theorem catalogue_pairwise :
    catalogue.Pairwise (fun P Q => ∀ F : PlaneMap, P.image F ≠ Q) := by
  refine inequivalent_of_tags (L:=Moment.paired) ?_ tags_ok ?_
  · rfl
  rw [show Moment.paired.map Prod.snd = tags from rfl]
  exact tags_distinct

end Atlas

end Directions.Critical
