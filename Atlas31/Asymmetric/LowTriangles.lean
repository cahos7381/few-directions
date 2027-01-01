/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Asymmetric.LowTest

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ShortAsym

open Complex

def triLabels (t : ℝ) : List ℂ :=
  [-I,(t-1) • I-1,1+I,1-t • I,(t-1) • I-2]

theorem triLabels_nonzero (t : ℝ) : 0 ∉ (1:ℂ)::triLabels t := by
  simp [triLabels,Complex.ext_iff]

theorem fano_test : Test (triLabels 2) 2 (tri 2) := by
  refine add_test (hit 0 ?_)
    (more_hits (hits 3 4 5 ?_ ?_ ?_) (last_hit (hits 5 4 3 ?_ ?_ ?_)))
    (add_test (hit 1 ?_) (last_hit (hits 4 5 3 ?_ ?_ ?_)) (done_test (hit 2 ?_)))
  all_goals norm_num [entry,triLabels,det]

theorem kite_test : Test (triLabels g) g (tri g) := by
  refine add_test (hit 0 ?_)
    (more_hits (hits 3 4 2 ?_ ?_ ?_) (last_hit (hits 5 4 3 ?_ ?_ ?_)))
    (add_test (hit 1 ?_) (last_hit (hits 4 0 3 ?_ ?_ ?_)) (done_test (hit 2 ?_)))
  all_goals norm_num [entry,triLabels,det]
  all_goals nlinarith only [g_sq,congrArg (fun x => g*x) g_sq]

theorem fano_critical : Critical (triangle 2) := by
  apply fano_test.critical (by norm_num) (tri_good (by norm_num)) (by simp [tri])
    (by simp [tri]) (triLabels_nonzero _)
  rw [tri_card (by norm_num)]
  decide

theorem kite_critical : Critical (triangle g) := by
  apply kite_test.critical (zero_lt_one.trans g_pos) (tri_good g_pos) (by simp [tri])
    (by simp [tri]) (triLabels_nonzero _)
  rw [tri_card g_pos]
  decide

end ShortAsym

end Directions.Critical
