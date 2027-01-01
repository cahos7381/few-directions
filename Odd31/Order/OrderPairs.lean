/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderAlign

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem symmetric_witnesses : symmetricTies.all witnessed = true := by decide +kernel

end OrderTypes

end Directions.Critical
