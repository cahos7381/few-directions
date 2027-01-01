/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.SecondLower.CGSharpCount

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Sharp

/-! Explicit logarithmic parameters for the local potential. -/

open Real

variable {L l D W : ℝ} {i : ℕ}

def depth (L : ℝ) := ⌈L*log L⌉₊

def cutoff (l : ℝ) := l-3*log l

def reserve (L l : ℝ) := 2*L/l^2

def ceiling (L l : ℝ) := L+6*l

def loss (l : ℝ) := (6*log l+7)/l

theorem cutoff_bounds (hl : 64≤l) : l/2 ≤ cutoff l ∧ cutoff l ≤ l := by
  have hp : 0<l := by linarith
  have hx := log_le_sub_one_of_pos (show 0<l/(2:ℝ)^4 by positivity)
  rw [log_div hp.ne' (by positivity),log_pow] at hx
  norm_num at hx
  have hy := log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have hz := log_nonneg (show 1≤l by linarith)
  unfold cutoff
  constructor <;> linarith

theorem cutoff_pos (hl : 64≤l) : 0<cutoff l := by linarith [(cutoff_bounds hl).1]

theorem quartic (hp : 0<L) (hl : 64≤log L) : (log L)^4 ≤ L := by
  have hx : 0<log L := by linarith
  have hu : 4*log (log L)≤log L := by
    have hh := (cutoff_bounds hl).1
    unfold cutoff at hh
    linarith
  apply (log_le_log_iff (by positivity) hp).mp
  rw [log_pow]
  norm_num
  exact hu

theorem ceiling_logs (hp : 0<L) (hl : 64≤log L) :
    log L ≤ log (ceiling L (log L)) ∧ log (ceiling L (log L)) ≤ log L+1 := by
  have hx : 0<log L := by linarith
  have hu := Tail.log_square hx hp
  have hh : ceiling L (log L) ≤ L*2 := by
    unfold ceiling
    nlinarith [mul_le_mul_of_nonneg_left hl hx.le]
  have hv : L≤ceiling L (log L) := le_add_of_nonneg_right (by positivity)
  have ht := log_le_log (hp.trans_le hv) hh
  rw [log_mul hp.ne' (by norm_num)] at ht
  exact ⟨log_le_log hp hv,by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]⟩

theorem reserve_bounds (hp : 0<L) (hl : 64≤log L) :
    let l := log L
    cutoff l+1≤reserve L l ∧ exp (cutoff l)*(1+log (ceiling L l)) ≤ reserve L l := by
  let l := log L
  have hx : 0<l := by unfold l;linarith
  have he : exp (cutoff l)=L/l^3 := by
    rw [cutoff,exp_sub,show exp l=L from exp_log hp,
      show 3*log l=log (l^3) by rw [log_pow];norm_num,exp_log (by positivity)]
  have hu := (cutoff_bounds hl).2
  have ht := quartic hp hl
  have hv := (ceiling_logs hp hl).2
  change 64≤l at hl
  change cutoff l≤l at hu
  change l^4≤L at ht
  change log (ceiling L l)≤l+1 at hv
  constructor
  · change cutoff l+1≤reserve L l
    unfold reserve
    rw [le_div_iff₀ (by positivity)]
    have ha : cutoff l+1≤2*l^2 := by nlinarith
    linarith only [ht,mul_le_mul_of_nonneg_right ha (show 0≤l^2 by positivity)]
  change exp (cutoff l)*(1+log (ceiling L l)) ≤ reserve L l
  rw [he,reserve]
  field_simp
  linarith

theorem depth_lower (hl : 64≤log L) :
    L≤((depth L:ℝ)+1)*(1/log L) := by
  have hx : 0<log L := by linarith
  have h : L*log L ≤ (depth L:ℝ) := Nat.le_ceil _
  field_simp
  linarith

theorem depth_upper (hp : 0<L) (hl : 64≤log L) :
    log ((depth L:ℝ)+1) ≤ 3*log L := by
  have hx : 0<log L := by linarith
  have h : (depth L:ℝ)<L*log L+1 := Nat.ceil_lt_add_one (by positivity)
  have hu := log_le_sub_one_of_pos hp
  have hv : 2≤L := by linarith
  have h₃ : (depth L:ℝ)+1 ≤ L^3 := by
    nlinarith [mul_le_mul_of_nonneg_left hu hp.le,
      mul_le_mul_of_nonneg_left hv (show 0≤L^2 by positivity)]
  have ht := log_le_log (by positivity) h₃
  rw [log_pow] at ht
  norm_num at ht
  exact ht

end Directions.Critical.ComplexGap.Sharp
