/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.CountRun

/-!
# Checked subset counts for the five models
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


namespace Count
set_option maxHeartbeats 0

theorem primary_two : tally true 0 2 = 12 := by decide +kernel
theorem primary_three : tally true 0 3 = 32 := by decide +kernel
theorem second_two : tally true 1 2 = 25 := by decide +kernel
theorem second_three : tally true 1 3 = 79 := by decide +kernel
theorem usual_two (i : Fin 5) : tally false i 2 = 28 := by fin_cases i <;> decide +kernel
theorem usual_three (i : Fin 5) : tally false i 3 = 94 := by fin_cases i <;> decide +kernel

end Count

end Fourteen
