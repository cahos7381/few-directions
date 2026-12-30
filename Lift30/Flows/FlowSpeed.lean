/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.FlowOrigin

/-!
# Speed marks and telescoping along a tagged trajectory
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Topology Function Average
variable {Ω : Type*}

namespace Flow

variable (P : Flow Ω)

def stepSize (ω : Ω) : ℝ := P.rank ω 1 0

theorem stepSize_bound (ω : Ω) : |P.stepSize ω| ≤ 1 := by
  unfold stepSize
  exact_mod_cast (show |P.rank ω 1 0| ≤ 1 by simpa using P.local_step ω 0)

def speed (ω : Ω) (i : ℤ) : ℝ :=
  upper P.follow.pos P.stepSize (P.space.move i ω)

theorem speed_bound (ω : Ω) (i : ℤ) : |P.speed ω i| ≤ 1 :=
  abs_upper_le P.stepSize_bound _ _

theorem origin_shift (ω : Ω) (t k i : ℤ) :
    P.space.move (P.rank ω t i - k) (P.root ω t k) =
      P.follow.move t (P.space.move i ω) := by
  change _ = P.root (P.space.move i ω) t _
  rw [root, root, P.spatial, zero_add, P.comm t i, ← P.space.add, ← P.space.add,
    sub_add_cancel, sub_add_cancel]

theorem speed_root (ω : Ω) (t k i : ℤ) :
    P.speed (P.root ω t k) (P.rank ω t i - k) = P.speed ω i := by
  rw [speed, speed, P.origin_shift]
  exact Axis.move_fixed (U := P.follow) (upper P.follow.pos P.stepSize)
    (upper_invariant P.stepSize_bound P.follow.pos) t _

theorem speed_spatial (ω : Ω) (k i : ℤ) :
    P.speed (P.space.move k ω) i = P.speed ω (i+k) := by
  rw [speed, speed, ← P.space.add]

theorem jump (ω : Ω) (t : ℤ) :
    P.stepSize (P.follow.move t ω) = (P.rank ω (t+1) 0:ℝ) - P.rank ω t 0 := by
  rw [stepSize, rank_follow, Int.cast_sub]

theorem forward_sum (ω : Ω) (n : ℕ) :
    birkhoffSum P.follow.pos P.stepSize n ω = (P.rank ω n 0:ℝ) := by
  induction n with
  | zero => simp [birkhoffSum, P.initial]
  | succ n ih =>
    unfold birkhoffSum at ih ⊢
    rw [sum_range_succ, ih, ← P.follow.nat_move, P.jump, Nat.cast_succ]
    ring

theorem reverse_sum (ω : Ω) (n : ℕ) :
    birkhoffSum P.follow.neg P.stepSize n (P.follow.neg ω) = -(P.rank ω (-(n:ℤ)) 0:ℝ) := by
  induction n with
  | zero => simp [birkhoffSum, P.initial]
  | succ n ih =>
    unfold birkhoffSum at ih ⊢
    rw [sum_range_succ, ih, ← Function.iterate_succ_apply, ← P.follow.neg_move, P.jump,
      Nat.cast_succ, show -((n:ℤ)+1)+1 = -(n:ℤ) by omega]
    ring

theorem forward_avg (ω : Ω) (n : ℕ) :
    birkhoffAverage ℝ P.follow.pos P.stepSize n ω = (P.rank ω n 0:ℝ) / (n:ℝ) := by
  rw [birkhoffAverage, P.forward_sum, smul_eq_mul, div_eq_inv_mul]

theorem reverse_avg (ω : Ω) (n : ℕ) :
    birkhoffAverage ℝ P.follow.neg P.stepSize n (P.follow.neg ω) =
      (P.rank ω (-(n:ℤ)) 0:ℝ) / (-(n:ℝ)) := by
  rw [birkhoffAverage, P.reverse_sum, smul_eq_mul, div_neg, div_eq_inv_mul, mul_neg]

variable [MeasurableSpace Ω] {μ : Measure Ω} {P}

theorem Stationary.measurable_step (h : P.Stationary μ) : Measurable P.stepSize :=
  (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp (h.ranks 1 0)

theorem Stationary.measurable_speed (h : P.Stationary μ) (i : ℤ) :
    Measurable (fun ω => P.speed ω i) :=
  (measurable_upper (h.follow 1).measurable h.measurable_step).comp (h.space i).measurable

end Flow

end Directions.BandGap.Lift.Rank
