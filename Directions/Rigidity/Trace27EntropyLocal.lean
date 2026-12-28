module

public import Directions.Rigidity.Trace27EntropyBasic

/-!
# The Euler difference of an additive array vanishes
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Wolff

open Filter Complex
open scoped Topology Classical

variable {u f g : ℂ → ℝ} {z v w : ℂ} {a b c d h r t R M C x y : ℝ}

theorem grid_pp (hab : a ≤ b) (hac : a ≤ c) (hbd : b ≤ d) (hcd : c ≤ d) :
    gridDiff a b c d = d - c - (b - a) := by
  rw [gridDiff,max_eq_right hab,max_eq_right hac,max_eq_right hbd,max_eq_right hcd,
    max_eq_right hbd]
  ring

theorem grid_pn (hab : a ≤ b) (hac : c ≤ a) (hbd : d ≤ b) (hcd : c ≤ d) :
    gridDiff a b c d = -(d - c - (b - a)) := by
  rw [gridDiff,max_eq_right hab,max_eq_left hac,max_eq_left hbd,max_eq_right hcd,
    max_eq_left hbd]
  ring

theorem grid_np (hab : b ≤ a) (hac : a ≤ c) (hbd : b ≤ d) (hcd : d ≤ c) :
    gridDiff a b c d = -(d - c - (b - a)) := by
  rw [gridDiff,max_eq_left hab,max_eq_right hac,max_eq_right hbd,max_eq_left hcd,
    max_eq_right hac]
  ring

theorem grid_nn (hab : b ≤ a) (hac : c ≤ a) (hbd : d ≤ b) (hcd : d ≤ c) :
    gridDiff a b c d = d - c - (b - a) := by
  rw [gridDiff,max_eq_left hab,max_eq_left hac,max_eq_left hbd,max_eq_left hcd,
    max_eq_left hac]
  ring

theorem grid_flat (a b c : ℝ) : gridDiff a b c (c + (b-a)) = 0 := by
  rcases le_total a b with h | h <;> rcases le_total a c with k | k
  · rw [grid_pp h k (by linarith) (by linarith)]
    ring
  · rw [grid_pn h k (by linarith) (by linarith)]
    ring
  · rw [grid_np h k (by linarith) (by linarith)]
    ring
  rw [grid_nn h k (by linarith) (by linarith)]
  ring

theorem max_abs_bound (x y z : ℝ) : |max x y - max x z| ≤ |y-z| := by
  apply abs_sub_le_iff.mpr
  exact ⟨(max_sub_max_le_max ..).trans (max_le (by simp) (le_abs_self _)),
    (max_sub_max_le_max ..).trans (max_le (by simp)
      ((le_abs_self _).trans_eq (abs_sub_comm ..)))⟩

theorem grid_lipschitz (a b c d t : ℝ) :
    |gridDiff a b c d - gridDiff a b c t| ≤ 9*|d-t| := by
  have h := abs_sub_le_iff.mp (max_abs_bound b d t)
  have k := abs_sub_le_iff.mp (max_abs_bound c d t)
  have l := abs_sub_le_iff.mp ((max_abs_bound (max a b) (max c d) (max c t)).trans
    (max_abs_bound c d t))
  have p := abs_sub_le_iff.mp (le_refl |d-t|)
  rw [abs_sub_le_iff,gridDiff,gridDiff]
  constructor <;> linarith

theorem grid_bound (a b c d : ℝ) :
    |gridDiff a b c d| ≤ 9*|d - c - (b-a)| := by
  have h := grid_lipschitz a b c d (c+(b-a))
  rwa [grid_flat,sub_zero,← sub_sub] at h

def polarity (x y : ℝ) : ℝ :=
  if 0 < x*y then 1 else if x*y < 0 then -1 else 0

def aligned (x a b : ℝ) : Prop := (0 < x → a ≤ b) ∧ (x < 0 → b ≤ a)

theorem grid_aligned (hx : x ≠ 0) (hy : y ≠ 0)
    (hab : aligned x a b) (hac : aligned y a c)
    (hbd : aligned y b d) (hcd : aligned x c d) :
    gridDiff a b c d = polarity x y * (d - c - (b-a)) := by
  rcases hx.lt_or_gt with h | h <;> rcases hy.lt_or_gt with k | k
  · rw [grid_nn (hab.2 h) (hac.2 k) (hbd.2 k) (hcd.2 h),polarity,
      ite_eq_left (mul_pos_of_neg_of_neg h k),one_mul]
  · have l := mul_neg_of_neg_of_pos h k
    rw [grid_np (hab.2 h) (hac.1 k) (hbd.1 k) (hcd.2 h),
      polarity,ite_eq_right l.not_gt,ite_eq_left l,neg_one_mul]
  · have l := mul_neg_of_pos_of_neg h k
    rw [grid_pn (hab.1 h) (hac.2 k) (hbd.2 k) (hcd.1 h),
      polarity,ite_eq_right l.not_gt,ite_eq_left l,neg_one_mul]
  rw [grid_pp (hab.1 h) (hac.1 k) (hbd.1 k) (hcd.1 h),polarity,ite_eq_left (mul_pos h k),one_mul]

end Wolff
end Directions
