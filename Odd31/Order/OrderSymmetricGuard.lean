/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderGuard

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

namespace Check

def specGuard (q : Spec) := valid q.1 (sequence q)

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

theorem segment0 : ((specs.drop 0).take 16).all specGuard = true := by decide +kernel
theorem segment1 : ((specs.drop 16).take 19).all specGuard = true := by decide +kernel
theorem segment2 : ((specs.drop 35).take 14).all specGuard = true := by decide +kernel
theorem segment3 : ((specs.drop 49).take 7).all specGuard = true := by decide +kernel
theorem segment4 : ((specs.drop 56).take 4).all specGuard = true := by decide +kernel
theorem segment5 : ((specs.drop 60).take 3).all specGuard = true := by decide +kernel
theorem segment6 : ((specs.drop 63).take 2).all specGuard = true := by decide +kernel
theorem segment7 : ((specs.drop 65).take 18).all specGuard = true := by decide +kernel
theorem segment8 : ((specs.drop 83).take 16).all specGuard = true := by decide +kernel
theorem segment9 : ((specs.drop 99).take 11).all specGuard = true := by decide +kernel

theorem all_guards : specs.all specGuard = true := by
  have he : specs = ((specs.drop 0).take 16) ++
      ((specs.drop 16).take 19) ++
      ((specs.drop 35).take 14) ++
      ((specs.drop 49).take 7) ++
      ((specs.drop 56).take 4) ++
      ((specs.drop 60).take 3) ++
      ((specs.drop 63).take 2) ++
      ((specs.drop 65).take 18) ++
      ((specs.drop 83).take 16) ++
      ((specs.drop 99).take 11) := by rfl
  rw [he]
  simp only [List.all_append,Bool.true_and,segment0,segment1,segment2,segment3,segment4,segment5,segment6,segment7,segment8,segment9]

theorem catalogue_guard {P : Finset ℂ} (h : P ∈ catalogue) : Balanced P 0 ∧ Guard P := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  exact ⟨balanced_doubled _,valid_sound (sequence_ok hq) (List.all_eq_true.mp all_guards _ hq)⟩

end Check

end OrderTypes

end Directions.Critical
