/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.AveragePoint
public import Lift30.Ranks.TailGrid
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Centered rank averages for a two-sided action
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Average

open MeasureTheory Topology Tail
variable {Ω : Type*}

structure Axis (Ω : Type*) where
  move : ℤ → Ω → Ω
  zero : ∀ ω, move 0 ω = ω
  add : ∀ i j ω, move (i + j) ω = move i (move j ω)

namespace Axis

variable (U : Axis Ω)

abbrev pos := U.move 1
abbrev neg := U.move (-1)

theorem inverse : Function.LeftInverse U.neg U.pos := fun ω => by
  rw [neg, pos, ← U.add, neg_add_cancel, U.zero]

theorem inverse' : Function.LeftInverse U.pos U.neg := fun ω => by
  rw [neg, pos, ← U.add, add_neg_cancel, U.zero]

theorem nat_move (j : ℕ) (ω : Ω) : U.move j ω = U.pos^[j] ω := by
  induction j with
  | zero => simp [U.zero]
  | succ j ih => rw [Nat.cast_succ, add_comm, U.add, ih, Function.iterate_succ_apply']

theorem neg_move (j : ℕ) (ω : Ω) : U.move (-(j:ℤ)) ω = U.neg^[j] ω := by
  induction j with
  | zero => simp [U.zero]
  | succ j ih =>
    rw [Nat.cast_succ, neg_add_rev, U.add, ih, Function.iterate_succ_apply']

def avg (g : Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (2 * (n:ℝ) + 1)⁻¹ * ∑ j ∈ Tail.axis n, g (U.move j ω)

theorem avg_const (c : ℝ) (n : ℕ) (ω : Ω) : U.avg (fun _ => c) n ω = c := by
  have hp : 2 * (n:ℝ) + 1 ≠ 0 := by positivity
  simp [avg, hp]

theorem avg_mono {g h : Ω → ℝ} (hh : ∀ x, g x ≤ h x) (n : ℕ) (ω : Ω) :
    U.avg g n ω ≤ U.avg h n ω :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => hh _) (by positivity)

theorem avg_abs_sub_le (g h : Ω → ℝ) (n : ℕ) (ω : Ω) :
    |U.avg g n ω - U.avg h n ω| ≤ U.avg (fun x => |g x - h x|) n ω := by
  rw [avg, avg, avg, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity)

theorem avg_bound {g : Ω → ℝ} {C : ℝ} (hh : ∀ x, |g x| ≤ C) (n : ℕ) (ω : Ω) :
    |U.avg g n ω| ≤ C := by
  apply abs_le.mpr
  constructor
  · exact (U.avg_const (-C) n ω).ge.trans (U.avg_mono (fun x => (abs_le.mp (hh x)).1) n ω)
  · exact (U.avg_mono (h := fun _ => C) (fun x => (abs_le.mp (hh x)).2) n ω).trans
      (U.avg_const C n ω).le

theorem axis_sum (g : ℤ → ℝ) (n : ℕ) :
    ∑ i ∈ Tail.axis n, g i = (∑ j ∈ range (n+1), g j) + (∑ j ∈ range (n+1), g (-j : ℤ)) - g 0 := by
  induction n with
  | zero => simp [Tail.axis]
  | succ n ih =>
    have he : Tail.axis (n + 1) = insert ((n:ℤ)+1) (insert (-(n:ℤ)-1) (Tail.axis n)) := by
      ext z
      simp only [Tail.axis, mem_Icc, Nat.cast_add, Nat.cast_one, mem_insert]
      omega
    have ha : (n:ℤ)+1 ∉ insert (-(n:ℤ)-1) (Tail.axis n) := by simp [Tail.axis]; omega
    have hb : -(n:ℤ)-1 ∉ Tail.axis n := by simp [Tail.axis]
    rw [he, sum_insert ha, sum_insert hb, ih, sum_range_succ _ (n+1),
      sum_range_succ _ (n+1), Nat.cast_succ, neg_add, sub_eq_add_neg (-(n:ℤ)) 1]
    ring

variable [MeasurableSpace Ω] {μ : Measure Ω}

def Preserves (μ : Measure Ω) : Prop := ∀ i, MeasurePreserving (U.move i) μ μ

theorem Preserves.measurable {U : Axis Ω} (h : U.Preserves μ) {g : Ω → ℝ}
    (hg : Measurable g) (n : ℕ) : Measurable (U.avg g n) :=
  measurable_const.mul <| Finset.measurable_fun_sum _ fun i _ => hg.comp (h i).measurable

end Axis

end Directions.BandGap.Lift.Average
