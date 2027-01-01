/-
Few Directions Project. Apache-2.0.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-- Relative entropy with the affine terms included for a nonnegative
pointwise potential. The second entry is the predicted mass. -/
def loss (x y : ℝ) : ℝ := x * Real.log (x/y) - x + y

variable {x y z a b l r d u v : ℝ}

theorem log_tangent (hx : 0 < x) (hy : 0 < y) :
    x - y ≤ x * Real.log (x/y) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  rw [Real.log_div hx.ne' hy.ne']
  have h' := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub,mul_sub, mul_div_cancel₀ _ hx.ne'] at h'
  nlinarith only [h']

theorem loss_nonneg (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ loss x y := by
  rcases hx.eq_or_lt with he|he
  · simp [←he,loss,hy.le]
  unfold loss
  linarith only [log_tangent he hy]

theorem loss_scaled (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 < z) :
    loss x y = loss x z + x*Real.log (z/y) + y - z := by
  rcases hx.eq_or_lt with he|he
  · simp [←he,loss]
  simp only [loss,Real.log_div he.ne' hy.ne',Real.log_div he.ne' hz.ne',
    Real.log_div hz.ne' hy.ne']
  ring

theorem loss_quad (hx : 0 ≤ x) (hy : 0 < y) :
    (x-y)^2 ≤ 2*(x+y)*loss x y := by
  let z := (x+y)/2
  have hz : 0 < z := by unfold z; positivity
  rw [loss_scaled hx hy hz]
  have h := mul_le_mul_of_nonneg_left (log_tangent hz hy) hx
  have hu := mul_nonneg hz.le (loss_nonneg hx hz)
  unfold z at *
  linarith only [h,hu]

theorem binary_gain (hl : 0 ≤ l) (hr : 0 ≤ r) (hu : 0 < u) :
    (l-r)^2 / (l+r) ≤ 12 * (loss l u + loss r u - loss (l+r) (u+u)) := by
  rcases (add_nonneg hl hr).eq_or_lt with he|ht
  · have : l = 0 := by linarith
    have : r = 0 := by linarith
    subst l r
    simp [loss]
  have hh : 0 < (l+r)/2 := by positivity
  have hs : loss l u + loss r u - loss (l+r) (u+u) =
      loss l ((l+r)/2) + loss r ((l+r)/2) := by
    rw [loss_scaled hl hu hh,loss_scaled hr hu hh]
    have hh' : ((l+r)/2)/u=(l+r)/(u+u) := by
      rw [div_div, two_mul]
    rw [hh']
    unfold loss
    ring
  rw [hs,div_le_iff₀ ht]
  have h₁ := loss_quad hl hh
  have h₂ := loss_nonneg hr hh
  have h₃ := loss_nonneg hl hh
  nlinarith only [h₁,mul_nonneg hr h₃,mul_nonneg ht.le h₂]

/-- No entropy is spent on an exactly balanced split. The recursive
coefficient for the two children's weighted discrepancies is below one. -/
theorem deviation_split (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hd : 0 ≤ d) (hb : d ≤ l+r) (hs : d ≤ max a b + |l-r|/2) :
    d^2/(l+r) ≤ (3/4:ℝ)*(a^2/l+b^2/r) + 16*((l-r)^2/(l+r)) := by
  have ha : 0 ≤ a^2/l := by positivity
  have hc : 0 ≤ b^2/r := by positivity
  by_cases h : l+r ≤ 4*|l-r|
  · have hw : d^2 ≤ 16*(l-r)^2 := by
      have hv : d ≤ 4*|l-r| := hb.trans h
      nlinarith only [sq_abs (l-r),pow_le_pow_left₀ hd hv 2]
    have h' := div_le_div_of_nonneg_right hw (add_nonneg hl hr)
    rw [mul_div_assoc] at h'
    linarith only [ha,hc,h']
  have h₀ := abs_nonneg (l-r)
  have hx := le_abs_self (l-r)
  have hy := neg_le_abs (l-r)
  have ht : 0 < l+r := by linarith
  have h' : d^2 ≤ (6/5:ℝ)*(max a b)^2 + 16*(l-r)^2 := by
    have hh := pow_le_pow_left₀ hd hs 2
    nlinarith only [hh,sq_nonneg (max a b-5/2*|l-r|),sq_abs (l-r)]
  rw [div_le_iff₀ ht,add_mul,mul_assoc 16,div_mul_cancel₀ _ ht.ne']
  rcases max_choice a b with he|he
  · rw [he] at h'
    have hp : 0 < l := by linarith
    have hw : 8*l ≤ 5*(l+r) := by linarith
    have hv := mul_le_mul_of_nonneg_right hw ha
    rw [mul_assoc, mul_div_cancel₀ _ hp.ne'] at hv
    nlinarith only [h',hv,mul_nonneg hc ht.le]
  rw [he] at h'
  have hp : 0 < r := by linarith
  have hw : 8*r ≤ 5*(l+r) := by linarith
  have hv := mul_le_mul_of_nonneg_right hw hc
  rw [mul_assoc, mul_div_cancel₀ _ hp.ne'] at hv
  nlinarith only [h',hv,mul_nonneg ha ht.le]

theorem paid_split (hl : 0 ≤ l) (hr : 0 ≤ r) (hu : 0 < u)
    (hd : 0 ≤ d) (hb : d ≤ l+r) (hs : d ≤ max a b + |l-r|/2) :
    d^2/(l+r) + 192*loss (l+r) (u+u) ≤
      (3/4:ℝ)*(a^2/l+b^2/r) + 192*(loss l u + loss r u) := by
  linarith only [binary_gain hl hr hu,deviation_split hl hr hd hb hs]

end Directions.BandGap.Lift.Polar
