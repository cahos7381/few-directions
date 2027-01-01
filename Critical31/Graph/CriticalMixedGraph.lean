/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Graph.CriticalMixedData

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Kernel verification of the 179 states and every outgoing transition. -/

open IndexedSpokes.RatWindow

namespace MixCert

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem graph_checked : graphCheck graph = true := by decide +kernel

end MixCert

end Directions.Critical
