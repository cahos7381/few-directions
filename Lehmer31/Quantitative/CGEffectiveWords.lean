/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Quantitative.CGCollision

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Effective

/-! A finite, unconditional estimate for every multiplier of infinite order. -/

open Real MeasureGrowth

def gain (n : ℕ) : ℝ := 1/(112*17^3)*ratio (1+log n)^3

theorem gain_range {n : ℕ} (hn : 1≤n) : 0<gain n ∧ gain n≤1 := by
  have h : 1≤1+log n := le_add_of_nonneg_right (log_nonneg (by exact_mod_cast hn))
  have hh := ratio_pos h
  have hu := pow_le_one₀ hh.le (ratio_one h) (n:=3)
  unfold gain
  exact ⟨by positivity,by linarith⟩

theorem gain_mass {q : ℂ} {n : ℕ} (hq : q≠0) (ht : Infinite q) (hi : IsIntegral ℤ q)
    (hd : (minpoly ℤ q).natDegree ≤ n) : gain n ≤ log (mass q) := by
  apply le_trans _ (dobrowolski_explicit q hq ht hi)
  have hh := dob_degree_one hi
  have hp : 1≤1+log ((minpoly ℤ q).natDegree:ℝ) := le_add_of_nonneg_right (log_nonneg hh)
  have hv := add_le_add_right (log_le_log (zero_lt_one.trans_le hh) (Nat.cast_le.mpr hd)) 1
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (ratio_pos (hp.trans hv)).le (ratio_anti hp hv) 3) (by positivity)

theorem word_count {q : ℂ} {n : ℕ} (hq : q≠0) (ht : Infinite q) (hn : 1≤n) :
    exp ((n:ℝ)*(gain n/51)) ≤ ((digits 2 q n).card:ℝ) := by
  have hr := gain_range hn
  rcases relation_or_full q n with ⟨hi,hd⟩|hu
  · have hm := mass_positive hi
    have h₀ : 1 < mass q^2 := one_lt_pow₀ (nontorsion_mass hq ht hi) (by decide)
    apply le_trans _ (value_count hi h₀ n)
    rw [exp_natCast_mul]
    exact pow_le_pow_left₀ (exp_pos _).le
      ((le_log_iff_exp_le (inv_pos.mpr (rate_pos _))).mp
        (log_rate hr.1.le hr.2 hm (gain_mass hq ht hi hd))) _
  have h : exp (gain n/51) ≤ 2 :=
    (le_log_iff_exp_le (by norm_num)).mp (by linarith [Param.log_two])
  rw [exp_natCast_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le h _).trans (by exact_mod_cast hu)

end Effective

end ComplexGap

end Directions.Critical
