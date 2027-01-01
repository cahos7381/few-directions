/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.SecondLower.CGSharpScale

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Sharp

/-! Quantitative cancellation of the constant term. -/

open Real

variable {k e L l D W H : ℝ}

theorem reciprocal (hl : 64≤l) :
    1/cutoff l ≤ 1/l+6*log l/l^2 := by
  have hp : 0<l := by linarith
  have hd := cutoff_pos hl
  have hh := (cutoff_bounds hl).1
  have hg := log_nonneg (by linarith : 1≤l)
  field_simp
  have ht := mul_le_mul_of_nonneg_left hh hg
  unfold cutoff at ht ⊢
  linarith only [ht]

theorem payment (hp : 0<L) (hl : 64≤l) (hc : l^4 ≤ L)
    (hh : H≤L+3*l) (hw : log (ceiling L l)≤l+1) :
    H+ceiling L l/cutoff l+reserve L l+1+log (ceiling L l) ≤
      L*(1+1/l+(6*log l+3)/l^2) := by
  have hp' : 0<l := by linarith
  have hd := cutoff_pos hl
  have hu : 6*l/cutoff l ≤ 12 := by
    rw [div_le_iff₀ hd]
    linarith only [(cutoff_bounds hl).1]
  have hv : 4*l+14 ≤ L/l^2 := by
    rw [le_div_iff₀ (by positivity)]
    have hx : 4*l+14 ≤ l^2 := by nlinarith
    linarith only [hc,mul_le_mul_of_nonneg_right hx (show 0≤l^2 by positivity)]
  have ht := mul_le_mul_of_nonneg_left (reciprocal hl) hp.le
  unfold ceiling at *
  unfold reserve
  simp only [div_eq_mul_inv] at hu hv ht ⊢
  linarith only [hu,hv,ht,hh,hw]

theorem slack (hl : 64≤l) (hw : log W≤l+1) :
    1/l*(1+log W/cutoff l) ≤ 4/l := by
  have hp : 0<l := by linarith
  have hd := cutoff_pos hl
  have ht : log W/cutoff l≤3 := (div_le_iff₀ hd).mpr (by linarith [(cutoff_bounds hl).1])
  have hu := mul_le_mul_of_nonneg_left ht (show 0≤1/l by positivity)
  simp only [div_eq_mul_inv] at hu ⊢
  linarith only [hu]

theorem rearrange (hk : 0≤k) (hl : 64≤l)
    (h : k*(1+l) ≤ e*L*(1+1/l+(6*log l+3)/l^2)+k*(4/l)) :
    k*(l-loss l) ≤ e*L := by
  have hp : 0<l := by linarith
  have hg := log_nonneg (by linarith : 1≤l)
  have hh : 0≤loss l := by unfold loss;positivity
  by_cases he : e*L ≤ k*l
  · have hu := mul_le_mul_of_nonneg_right he (show 0≤1/l+(6*log l+3)/l^2 by positivity)
    have hv : k*l*(1/l+(6*log l+3)/l^2)+k*(4/l)=k+k*loss l := by
      unfold loss
      field_simp
      ring
    linarith only [h,hu,hv]
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ hh) hk).trans (le_of_not_ge he)

theorem rate (hk : 0≤k) (he : 0≤e) (hp : 0<L) (hl : 64≤log L)
    (hh : H≤L+3*log L)
    (h : let l := log L
         let W := ceiling L l
         let D := cutoff l
         k*(1+log W) ≤ e*(H+W/D+reserve L l+1+log W)+k*(1/l*(1+log W/D))) :
    k*(log L-loss (log L)) ≤ e*L := by
  obtain ⟨hw,hw'⟩ := ceiling_logs hp hl
  apply rearrange hk hl
  have hu := payment hp hl (quartic hp hl) hh hw'
  have hv := slack hl hw'
  rw [mul_assoc e]
  exact (mul_le_mul_of_nonneg_left (add_le_add_right hw _) hk).trans
    (h.trans (add_le_add (mul_le_mul_of_nonneg_left hu he)
      (mul_le_mul_of_nonneg_left hv hk)))

end Directions.Critical.ComplexGap.Sharp
