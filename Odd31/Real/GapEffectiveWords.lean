/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Quantitative.CGUnconditional
public import Odd31.Real.GapSharp
public import Odd31.Boundary.BoundaryDigits

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

/-! Import the finite estimate into the ordered real projection argument. -/

open ComplexGap.Effective

theorem binary_real (q : ℝ) (n : ℕ) : Words.digits 2 q n = Words.words q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x
    rw [Words.digit_mem,Words.mem_next,ih]
    constructor
    · rintro ⟨i,hi,y,hy,rfl⟩
      refine ⟨y,hy,?_⟩
      interval_cases i <;> simp
    rintro ⟨y,hy,(rfl|rfl)⟩
    · exact ⟨0,by decide,y,hy,by simp⟩
    exact ⟨1,by decide,y,hy,by simp⟩

theorem effective_test {q z : ℝ} {n : ℕ} (hq : 1<q) (hz : 1≤z) (hn : 1≤n)
    (hu : (n:ℝ) ≤ 4*(ComplexGap.budget (ComplexGap.Effective.base z)*z)) :
    ComplexGap.Effective.base z ^ n ≤ ((Words.words q n).card:ℝ) := by
  have hq' : 1<‖(q:ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)];exact hq
  have hw := word_count (ComplexGap.nonzero hq') (ComplexGap.expanding hq') hn
  rw [ComplexGap.digits_ofReal,card_image_of_injective _ Complex.ofReal_injective,
    binary_real,Real.exp_natCast_mul] at hw
  exact (pow_le_pow_left₀ (zero_lt_one.trans (base_gt hz)).le (broad_gain hz hn hu) _).trans hw

theorem logConstant_bound {a : ℝ} (ha : 1<a) :
    logConstant a ≤ 40*ComplexGap.budget a := by
  have hp := Real.log_pos ha
  have h₁ : Real.log 6 ≤ 3 := by
    rw [show (6:ℝ) = 2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num),
      Real.log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)]
  unfold logConstant ComplexGap.budget
  field_simp
  linarith

end Boundary

end Directions.Critical
