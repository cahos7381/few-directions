/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Asymmetric.LowTriangles

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ShortAsym

open Complex

def spikeLabels : List ℂ :=
  [-I,⟨-r,1⟩,⟨1,1⟩,⟨r,-2⟩,⟨-r-1,1⟩,⟨r+2,1⟩,⟨-2*r-2,1⟩]

def pentLabels : List ℂ :=
  [-I,⟨-1,g⟩,⟨g,-g⟩,⟨-g,1⟩,⟨1,1⟩,⟨1,-g-1⟩,⟨-g-1,2*g⟩,⟨2*g,-g-1⟩,⟨-g-1,1⟩]

theorem spikeLabels_nonzero : 0 ∉ (1:ℂ)::spikeLabels := by
  simp [spikeLabels,Complex.ext_iff]

theorem pentLabels_nonzero : 0 ∉ (1:ℂ)::pentLabels := by
  have hg : 0 < g := zero_lt_one.trans g_pos
  simp [pentLabels,Complex.ext_iff,hg.ne,hg.ne']

theorem spike_test : Test spikeLabels r (thorn r) := by
  refine add_test (hit 0 ?_)
    (more_hits (hits 3 4 2 ?_ ?_ ?_)
      (more_hits (hits 5 4 1 ?_ ?_ ?_) (last_hit (hits 0 0 0 ?_ ?_ ?_))))
    (add_test (hit 1 ?_)
      (more_hits (hits 4 7 6 ?_ ?_ ?_) (last_hit (hits 6 7 5 ?_ ?_ ?_)))
      (add_test (hit 2 ?_) (last_hit (hits 7 6 3 ?_ ?_ ?_)) (done_test (hit 0 ?_))))
  all_goals norm_num [entry,spikeLabels,det]
  all_goals nlinarith only [r_sq,congrArg (fun x => r*x) r_sq]

theorem pent_test : Test pentLabels (g+1) (pent g) := by
  refine add_test (hit 0 ?_)
    (more_hits (hits 5 6 9 ?_ ?_ ?_)
      (more_hits (hits 8 6 5 ?_ ?_ ?_)
        (more_hits (hits 6 8 9 ?_ ?_ ?_) (last_hit (hits 9 8 5 ?_ ?_ ?_)))))
    (add_test (hit 1 ?_)
      (more_hits (hits 6 7 5 ?_ ?_ ?_)
        (more_hits (hits 9 7 6 ?_ ?_ ?_) (last_hit (hits 7 9 5 ?_ ?_ ?_))))
      (add_test (hit 2 ?_)
        (more_hits (hits 7 8 6 ?_ ?_ ?_) (last_hit (hits 5 8 7 ?_ ?_ ?_)))
        (add_test (hit 3 ?_) (last_hit (hits 8 9 7 ?_ ?_ ?_)) (done_test (hit 4 ?_)))))
  all_goals norm_num [entry,pentLabels,det]
  all_goals nlinarith only [g_sq,congrArg (fun x => g*x) g_sq]

theorem spike_critical : Critical (spike r) := by
  apply spike_test.critical (zero_lt_one.trans r_pos) (thorn_good r_pos) (by simp [thorn])
    (by simp [thorn]) spikeLabels_nonzero
  rw [thorn_card r_pos]
  decide

theorem pent_critical : Critical (pentagram g) := by
  apply pent_test.critical (by linarith [g_pos]) (pent_good g_pos) (by simp [pent])
    (by simp [pent]) pentLabels_nonzero
  rw [pent_card g_pos]
  decide

end ShortAsym

end Directions.Critical
