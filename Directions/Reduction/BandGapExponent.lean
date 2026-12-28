module

public import Directions.Reduction.BandGapMargin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Explicit conversion from depth in geometric scales to a power law
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {a : ℕ} {n k q : ℝ}

def depth (a : ℕ) (n k : ℝ) : ℕ :=
  ⌈2 * a * Real.log (2*n/k)⌉₊

def exponent (a : ℕ) (q : ℝ) := -(2:ℝ) * a * a * Real.log q

theorem ratio_pos (hk : 0 < k) (hkn : k ≤ n) : 0 < Real.log (2*n/k) := by
  apply Real.log_pos
  rw [lt_div_iff₀ hk]
  linarith

theorem depth_pos (ha : 2 ≤ a) (hk : 0 < k) (hkn : k ≤ n) :
    0 < depth a n k := by
  have hp : 0 < a := by omega
  exact Nat.ceil_pos.mpr (mul_pos (by positivity) (ratio_pos hk hkn))

theorem exponent_pos (ha : 2 ≤ a) (hq : 0 < q) (hq' : q < 1) :
    0 < exponent a q := by
  have hp : 0 < a := by omega
  have hs := Real.log_neg hq hq'
  unfold exponent
  exact mul_pos_of_neg_of_neg (by
    have : 0 < (2:ℝ)*a*a := by positivity
    linarith) hs

theorem growth_factor (ha : 2 ≤ a) :
    1 ≤ (2:ℝ) * a * Real.log (1 + (a:ℝ)⁻¹) := by
  have hp : 0 < a := by omega
  have hs := Real.one_sub_inv_le_log_of_pos
    (show 0 < 1 + (a:ℝ)⁻¹ by positivity)
  have hh : 1 - (1 + (a:ℝ)⁻¹)⁻¹ = 1 / ((a:ℝ)+1) := by
    field_simp
    ring
  rw [hh] at hs
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 2*a))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ) < a+1)]
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  linarith

theorem depth_size (ha : 2 ≤ a) (hk : 0 < k) (hkn : k ≤ n) :
    2*n ≤ (1 + (a:ℝ)⁻¹) ^ depth a n k * k := by
  have hn := hk.trans_le hkn
  have hl := (ratio_pos hk hkn).le
  have hi := (inverse_bounds ha).1
  have hg := (Real.log_pos (show 1 < 1 + (a:ℝ)⁻¹ by linarith)).le
  rw [← div_le_iff₀ hk,← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
  have hc : (2:ℝ)*a*Real.log (2*n/k) ≤ depth a n k := Nat.le_ceil _
  linarith [mul_le_mul_of_nonneg_right (growth_factor ha) hl,
    mul_le_mul_of_nonneg_right hc hg]

theorem radius_factor (ha : 2 ≤ a) (hk : 0 < k) (hkn : k ≤ n)
    (hq : 0 < q) (hq' : q < 1) :
    q^a * (k/(2*n))^(exponent a q) ≤ q ^ (a * depth a n k) := by
  have hp : 0 < a := by omega
  have hn := hk.trans_le hkn
  have hl := ratio_pos hk hkn
  have hs := Real.log_neg hq hq'
  have hc : ((depth a n k):ℝ) < 2*a*Real.log (2*n/k)+1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hr : 0 < k/(2*n) := by positivity
  have hw := Real.rpow_pos_of_pos hr (exponent a q)
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) hw.ne',Real.log_pow,Real.log_rpow hr,
    Real.log_pow,Nat.cast_mul]
  have hr' : Real.log (k/(2*n)) = -Real.log (2*n/k) := by
    rw [Real.log_div hk.ne' (by positivity),Real.log_div (by positivity) hk.ne']
    ring
  rw [hr',exponent]
  have hnl : (a:ℝ) * Real.log q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hs.le
  linarith [mul_le_mul_of_nonpos_right hc.le hnl]

end BandGap

end Directions
