/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Dobrowolski.DBKernel

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap.Dob

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {ι : Type*} {q x y z : ℂ} {n m i j : ℕ}

def scale (z : ℂ) := max (1:ℝ) ‖z‖

theorem scale_one (z : ℂ) : 1 ≤ scale z := le_max_left ..
theorem scale_pos (z : ℂ) : 0 < scale z := zero_lt_one.trans_le (scale_one _)
theorem norm_le_scale (z : ℂ) : ‖z‖ ≤ scale z := le_max_right ..

def fold (z : ℂ) := z / (scale z : ℂ)^2

theorem fold_le (z : ℂ) : ‖fold z‖ ≤ 1 := by
  have hh := scale_pos z
  rw [fold,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,
    div_le_one (by positivity)]
  exact (norm_le_scale z).trans (by simpa only [sq] using le_mul_of_one_le_right hh.le (scale_one z))

theorem distance (x y : ℂ) {R : ℝ} (h : 0<R) (hx : ‖x‖≤R) (hy : ‖y‖≤R) :
    ‖x-y‖ ≤ R * ‖1 - x * conj y / (R:ℂ)^2‖ := by
  have hb : (R:ℂ)^2≠0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr h.ne')
  rw [←div_self hb, ←sub_div,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos h,←mul_div_assoc,sq R,mul_div_mul_left _ _ h.ne',le_div_iff₀ h]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,Complex.sq_norm,Complex.normSq_sub,Complex.sq_norm,←Complex.ofReal_pow,
    Complex.normSq_sub,Complex.normSq_ofReal,Complex.re_ofReal_mul,Complex.conj_re,
    Complex.normSq_mul,Complex.normSq_conj]
  simp only [Complex.normSq_eq_norm_sq]
  nlinarith only [mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hx 2))
    (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hy 2))]

def factor (ε : ℝ) := ((1+ε)^2)⁻¹

theorem factor_pos {ε : ℝ} (h : 0<ε) : 0 < factor ε := by unfold factor;positivity

theorem factor_lt {ε : ℝ} (h : 0<ε) : factor ε < 1 := by
  exact inv_lt_one_of_one_lt₀ (by nlinarith : 1 < (1+ε)^2)

theorem log_distance {ε : ℝ} (h : 0<ε) (x y : ℂ) :
    Real.log ‖x-y‖ ≤
      Real.log (scale x) + Real.log (scale y) + ε +
      Real.log ‖1-(factor ε:ℂ)*fold x*conj (fold y)‖ +
      (if x=y then Real.log ε⁻¹ else 0) := by
  have hx := scale_pos x
  have hy := scale_pos y
  let R := (1+ε)*scale x*scale y
  have h₁ : 1+ε ≤ R := by
    exact (le_mul_of_one_le_right (by positivity) (scale_one x)).trans
      (le_mul_of_one_le_right (by positivity) (scale_one y))
  have hr : 0<R := (by positivity : 0<1+ε).trans_le h₁
  have hx' : ‖x‖ ≤ R := (norm_le_scale _).trans <|
    (le_mul_of_one_le_left hx.le (by linarith : 1≤1+ε)).trans
      (le_mul_of_one_le_right (by positivity) (scale_one y))
  have hy' : ‖y‖ ≤ R := (norm_le_scale _).trans <|
    le_mul_of_one_le_left hy.le (one_le_mul_of_one_le_of_one_le (by linarith) (scale_one _))
  let u := (factor ε:ℂ)*fold x*conj (fold y)
  have hu : ‖u‖ ≤ factor ε := by
    unfold u
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (factor_pos h)]
    have he := factor_pos h
    exact (mul_le_of_le_one_right (by positivity) (fold_le y)).trans
      (mul_le_of_le_one_right he.le (fold_le x))
  have hp : 0 < ‖1-u‖ := by
    have ht := norm_sub_norm_le 1 u
    rw [norm_one] at ht
    exact (sub_pos.mpr (hu.trans_lt (factor_lt h))).trans_le ht
  have hv : Real.log R ≤ Real.log (scale x) + Real.log (scale y) + ε := by
    unfold R
    rw [Real.log_mul (by positivity) hy.ne',Real.log_mul (by positivity) hx.ne']
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0<1+ε)]
  have hw : Real.log (R*‖1-u‖) ≤ Real.log (scale x)+Real.log (scale y)+ε+Real.log ‖1-u‖ := by
    rw [Real.log_mul hr.ne' hp.ne']
    exact add_le_add_left hv _
  split
  · rename_i he
    have hm : ε ≤ R*‖1-u‖ := by
      have ht := norm_sub_norm_le 1 u
      rw [norm_one] at ht
      have hf : ε ≤ (1+ε)*(1-factor ε) := by
        unfold factor
        field_simp
        nlinarith
      exact hf.trans (mul_le_mul h₁ ((sub_le_sub_left hu _).trans ht)
        (sub_nonneg.mpr (factor_lt h).le) hr.le)
    rw [sub_eq_zero.mpr he,norm_zero,Real.log_zero,Real.log_inv]
    exact by
      have hh := (Real.log_le_log h hm).trans hw
      exact sub_nonneg.mpr hh |>.trans_eq (by ring)
  rw [add_zero]
  have he : u = x*conj y / (R:ℂ)^2 := by
    unfold u factor fold R
    push_cast
    rw [map_div₀,map_pow,Complex.conj_ofReal]
    simp only [div_eq_mul_inv,mul_pow,mul_inv_rev]
    ring
  apply le_trans _ hw
  rw [he]
  exact Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr (by assumption)))
    (distance _ _ hr hx' hy')

end ComplexGap.Dob


end Directions.Critical
