module

public import Directions.Reduction.VistaScale

/-!
# Uniform projective separation away from the exceptional vertical line
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Vista

open scoped Classical
open Wiring Jet Polynomial
variable {P A : Finset ℂ} {x y z p q a b t u v : ℂ} {n m k h : ℕ}
  {W : ℂ → ℝ[X]} {Z F G : ℂ[X]}
variable {Q R : ℝ[X][X]}


def det (z x y : ℂ) := (x.im-z)*y.re - (y.im-z)*x.re

theorem determinant (z : ℂ) (hx : x.re ≠ 0) (hy : y.re ≠ 0) :
    chord (eye z x) (eye z y) * rho z x * rho z y = ‖det z x y‖ := by
  have ht := (height_pos (eye z x)).ne'
  have hu := (height_pos (eye z y)).ne'
  have he : det z x y = (eye z x-eye z y)*(x.re:ℂ)*(y.re:ℂ) := by
    have hi := ofReal_ne_zero.mpr hx
    have hj := ofReal_ne_zero.mpr hy
    unfold det eye
    field_simp
  rw [he,norm_mul,norm_mul,chord,rho_eye hx,rho_eye hy]
  field_simp

theorem det_im (z x y : ℂ) : (det z x y).im = z.im * (x.re-y.re) := by
  simp only [det,sub_im,mul_im,ofReal_im,ofReal_re]
  ring

theorem det_re (z x y : ℂ) :
    (det z x y).re = x.re*(x.im-y.im) - (x.im-z.re)*(x.re-y.re) := by
  simp only [det,sub_re,mul_re,ofReal_im,ofReal_re]
  ring

theorem det_lower (z x y : ℂ) :
    |x.re| * |z.im| * ‖x-y‖ ≤
       (|x.re|+|z.im|+|x.im-z.re|) * ‖det z x y‖ := by
  have hi := abs_im_le_norm (det z x y)
  rw [det_im,abs_mul] at hi
  have hr : |x.re| * |x.im-y.im| ≤ ‖det z x y‖ + |x.im-z.re| * |x.re-y.re| := by
    rw [← abs_mul,← abs_mul]
    have he := abs_re_le_norm (det z x y)
    rw [det_re] at he
    simpa only [sub_zero] using ((abs_sub_le _ _ 0).trans (add_le_add_left he _))
  have hl := norm_le_abs_re_add_abs_im (x-y)
  rw [sub_re,sub_im] at hl
  calc
    _ ≤ |x.re| * |z.im| * (|x.re-y.re|+|x.im-y.im|) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left hr (abs_nonneg z.im),
        mul_le_mul_of_nonneg_left hi (abs_nonneg x.re),
        mul_le_mul_of_nonneg_left hi (abs_nonneg (x.im-z.re))]

theorem separation (z : ℂ) (hx : x.re ≠ 0) (hy : y.re ≠ 0) :
    |x.re| * |z.im| * ‖x-y‖ ≤
       (|x.re|+|z.im|+|x.im-z.re|) * (chord (eye z x) (eye z y)*rho z x*rho z y) := by
  rw [determinant z hx hy]
  exact det_lower ..

theorem real_lower (t : ℂ) (d : ℝ) : |t.im| ≤ chord t d * height t ^ 2 := by
  have hh : height (conj t) = height t := by simp only [height,length,norm_conj]
  have he : chord d (conj t) = chord t d := by
    rw [symm,chord,chord,hh,← show conj (t-(d:ℂ)) = conj t-d by rw [map_sub,conj_ofReal],
      norm_conj]
  have h := triangle t d (conj t)
  rw [he,chord,hh,sub_conj,norm_mul,norm_I,mul_one,norm_real,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  have hc := (div_le_iff₀ (mul_pos (height_pos _) (height_pos _))).mp h
  linarith

theorem direction_sep (z : ℂ) (d : ℝ) (hx : x.re ≠ 0) :
    |z.im| * |x.re| ≤ chord (eye z x) d * rho z x ^ 2 := by
  have h := real_lower (eye z x) d
  have he : |(eye z x).im| = |z.im| / |x.re| := by
    rw [eye,div_ofReal_im,sub_im,ofReal_im,zero_sub,abs_div,abs_neg]
  rw [he] at h
  rw [rho_eye hx,norm_real,Real.norm_eq_abs,mul_pow]
  have hl := (div_le_iff₀ (abs_pos.mpr hx)).mp h
  linarith only [mul_le_mul_of_nonneg_right hl (abs_nonneg x.re)]

end Vista

end Directions
