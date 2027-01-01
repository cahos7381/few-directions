/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Quantitative.CGEffectiveWords

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Effective

/-! Schedule the word length from a size ratio alone. -/

open Real

def correction (z : ℝ) := ratio (1+log z)
def base (z : ℝ) := exp (1/(112*17^3)*(correction z / 48)^3/51)

variable {z : ℝ} {n : ℕ}

theorem level (hz : 1≤z) : 1≤1+log z := le_add_of_nonneg_right (log_nonneg hz)
theorem correct_pos (hz : 1≤z) : 0<correction z := ratio_pos (level hz)
theorem correct_small (hz : 1≤z) : correction z ≤ 1 := ratio_one (level hz)
theorem base_gt (hz : 1≤z) : 1 < base z := by
  rw [base,one_lt_exp_iff]
  have := correct_pos hz
  positivity

theorem budget_bound (hz : 1≤z) : budget (base z) * correction z ^ 3 ≤ 2^42 := by
  have hp := correct_pos hz
  have hh := pow_le_one₀ hp.le (correct_small hz) (n:=3)
  rw [budget,base,log_exp]
  field_simp
  linarith

theorem level_bound (hz : 1≤z) : budget (base z) ≤ 2^42*z^3 := by
  have h := level hz
  have hp := zero_lt_one.trans_le hz
  have ht : 1 ≤ correction z*z := by
    unfold correction ratio
    rw [div_mul_eq_mul_div,one_le_div (by linarith)]
    nlinarith [log_nonneg h,log_le_sub_one_of_pos hp]
  have hs := one_le_pow₀ ht (n:=3)
  have hb := budget_lower (base_gt hz)
  calc
    _ ≤ budget (base z) * ((correction z*z)^3) := le_mul_of_one_le_right (by linarith) hs
    _ = (budget (base z) * correction z ^ 3)*z^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (budget_bound hz) (by positivity)

theorem broad_gain (hz : 1≤z) (hn : 1≤n) (hu : (n:ℝ) ≤ 4*(budget (base z)*z)) :
    base z ≤ exp (gain n/51) := by
  have hp := zero_lt_one.trans_le hz
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hl := level hz
  have ht : (n:ℝ) ≤ 2^44*z^4 := by
    calc
      _ ≤ _ := hu
      _ ≤ 4*(2^42*z^3*z) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (level_bound hz) hp.le) (by norm_num)
      _ = _ := by ring
  have hh := log_le_log (zero_lt_one.trans_le hn') ht
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hh
  push_cast at hh
  have hb : 1+log n ≤ 48*(1+log z) := by
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hv : correction z / 48 ≤ ratio (1+log n) := by
    apply le_trans _ (ratio_anti (level hn') hb)
    unfold correction ratio
    generalize 1+log z = L at hl ⊢
    have hp' : 0<L := by linarith
    have hh' := log_le_log hp' (show L≤L*48 by linarith)
    field_simp
    linarith
  have := correct_pos hz
  rw [base,exp_le_exp,gain]
  gcongr

theorem local_gain (hz : 1≤z) (hn : 1≤n) (hu : (n:ℝ) ≤ budget (base z)*z) :
    base z ≤ exp (gain n/51) :=
  broad_gain hz hn (by linarith [Nat.cast_nonneg (α:=ℝ) n])

end Effective

end ComplexGap

end Directions.Critical
