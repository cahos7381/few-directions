/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.CountRun

/-!
# Four omissions and the two smaller checks
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


namespace Count
set_option maxHeartbeats 0

theorem primary_four : tally true 0 4 = 81 := by decide +kernel
theorem second_four : tally true 1 4 = 211 := by decide +kernel
theorem usual_four (i : Fin 5) : tally false i 4 = 266 := by fin_cases i <;> decide +kernel
theorem small_zero (gal : Bool) (i : Fin 5) : tally gal i 0 = 1 := by
  cases gal <;> fin_cases i <;> decide +kernel
theorem primary_one : tally true 0 1 = 3 := by decide +kernel
theorem second_one : tally true 1 1 = 4 := by decide +kernel
theorem usual_one (i : Fin 5) : tally false i 1 = 4 := by fin_cases i <;> decide +kernel

end Count

end Fourteen
