/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Transverse.CGSharpDCount

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.SharpD

/-! Explicit uniform parameters for d² ≤ log k. -/

open Real

variable {L l H r : ℝ} {d : ℕ}

def scale (d : ℕ) (l : ℝ) := l-log (d.factorial:ℝ)/(d:ℝ)

def base (L l : ℝ) := L/l^2

def roof (L l : ℝ) := L+2*base L l

theorem scale_eq (hd : 1≤d) (l : ℝ) :
    (d:ℝ)*scale d l=(d:ℝ)*l-log (d.factorial:ℝ) := by
  have hp : 0<(d:ℝ) := by positivity
  rw [scale,mul_sub,mul_div_cancel₀ _ hp.ne']

theorem scale_bounds (hd : 1≤d) (ha : (d:ℝ)^2 ≤ L) :
    log L/2≤scale d (log L) ∧ scale d (log L)≤log L := by
  have hp : 0<(d:ℝ) := by positivity
  have hu := log_le_log (by positivity) ha
  rw [log_pow] at hu
  norm_num at hu
  constructor
  · apply le_of_mul_le_mul_left _ hp
    rw [scale_eq hd]
    linarith only [mul_le_mul_of_nonneg_left hu hp.le,factorial_upper d]
  exact sub_le_self _ (div_nonneg (factorial_nonneg _) hp.le)

theorem log_estimate (hl : 64≤l) : 2*log 2+6*log l≤l := by
  have hp : 0<l := by linarith
  have hu := log_le_sub_one_of_pos (show 0<l/(2:ℝ)^4 by positivity)
  rw [log_div hp.ne' (by positivity),log_pow] at hu
  norm_num at hu
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem gap_bound (hp : 0<L) (hl : 64≤l) :
    2*gap (roof L l) (base L l) ≤ l/2 := by
  have hx : 0<l := by linarith
  have hb : 0<base L l := by unfold base;positivity
  have hw : 0<roof L l := by unfold roof;positivity
  have he : roof L l/base L l ≤ 2*l^2 := by
    unfold roof base
    field_simp
    nlinarith
  have hu := log_le_log (by positivity) he
  rw [log_div hw.ne' hb.ne',log_mul (by norm_num) (by positivity),log_pow] at hu
  norm_num at hu
  have hv := log_le_sub_one_of_pos (show 0<l/(2:ℝ)^4 by positivity)
  rw [log_div hx.ne' (by positivity),log_pow] at hv
  norm_num at hv
  unfold gap
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem base_large (hp : 0<L) (hl : 64≤log L) (ha : r^2≤L) :
    r*(1+log L)≤base L (log L) := by
  let l := log L
  have hx : 0<l := by unfold l;linarith
  have hl' : 64≤l := hl
  have hu : (2*l^3)^2 ≤ L := by
    apply (log_le_log_iff (by positivity) hp).mp
    rw [log_pow,log_mul (by norm_num) (by positivity),log_pow]
    norm_num
    linarith only [log_estimate hl',show l=log L from rfl]
  have he : r ≤ L/(2*l^3) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (r-2*l^3)]
  change r*(1+l)≤base L l
  calc
    _ ≤ L/(2*l^3)*(1+l) := by gcongr
    _ ≤ _ := by
      unfold base
      field_simp
      linarith

theorem height_bound (hp : 0<L) (hl : 64≤log L) (hh : H≤L+3*log L) :
    H+base L (log L)+1/log L ≤ roof L (log L) := by
  have hx : 0<log L := by linarith
  have hu : 1/log L≤1 := (div_le_one hx).mpr (by linarith)
  have hv : (log L)^2≤base L (log L) := by
    unfold base
    rw [le_div_iff₀ (by positivity)]
    linarith only [Sharp.quartic hp hl]
  unfold roof
  nlinarith

end Directions.Critical.ComplexGap.SharpD
