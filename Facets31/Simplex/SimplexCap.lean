/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Simplex.SimplexRise

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Simplex
open Real
open scoped Pointwise
variable {d k n m : ℕ} {x y z h : ℝ}

/-- A short secant on a rising coefficient lies below the unit secant,
after division by the value at the starting point. -/
theorem rise_short (d : ℕ) (hy : 0 < y) (hh : 0 ≤ h) (hh' : h ≤ 1) :
    y * (rise d (y+h) - rise d y) ≤ d*h*rise d y := by
  induction d with
  | zero => simp
  | succ d ih =>
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < d+1 by positivity)
    push_cast
    have h₁ := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ y+h+d by positivity)
    have h₂ := mul_nonneg (sub_nonneg.mpr hh') (show 0 ≤ (d:ℝ)*h*rise d y from
      mul_nonneg (by positivity) (rise_pos d hy).le)
    calc
      _ = y * ((y+h+d)*rise d (y+h) - (y+d)*rise d y) := by
        rw [← rise_succ, ← rise_succ]
        ring
      _ ≤ (d+1:ℝ) * h * ((y+d)*rise d y) := by linarith only [h₁, h₂]
      _ = _ := by rw [← rise_succ]; ring

/-- For a boundary size `rise d z`, the proposed upper bound on volume
in dimension `d+1` is `(z-1) * rise d z / (d+1)`. -/
def cap (d : ℕ) (z : ℝ) : ℝ := (z-1)*rise d z / (d+1)

theorem cap_mul (d : ℕ) (z : ℝ) :
    (d+1:ℝ) * cap d z = (z-1)*rise d z := by
  unfold cap
  field_simp

theorem cap_mono (d : ℕ) (hy : 1 ≤ y) (hyz : y ≤ z) : cap d y ≤ cap d z :=
  div_le_div_of_nonneg_right
    (mul_le_mul (by linarith) (rise_le d (by linarith) hyz)
      (rise_pos d (by linarith : 0 < y)).le (by linarith)) (by positivity)

@[simp] theorem cap_succ (d : ℕ) (x : ℝ) : cap d (x+1) = rise (d+1) x := by
  apply mul_left_cancel₀ (show (d+1 : ℝ) ≠ 0 by positivity)
  rw [cap_mul, rise_step, add_sub_cancel_right]

theorem cap_next (d : ℕ) (y : ℝ) : cap d (y+1) = cap d y + rise d y := by
  rw [cap_succ]
  apply mul_left_cancel₀ (show (d+1 : ℝ) ≠ 0 by positivity)
  rw [rise_succ, mul_add, cap_mul]
  ring

/-- Suppose the first layer has volume `rise d x` and fits in the remaining
boundary `rise d y`. Enlarging that boundary by at least the layer's own
isoperimetric cost increases the allowed volume by at least `rise d x`. -/
theorem cap_layer (hd : 0 < d) (hx : 1 ≤ x) (hxy : x ≤ y) (hz : 1 ≤ z)
    (h : rise d (x+1) - rise d x ≤ rise d z - rise d y) :
    cap d y + rise d x ≤ cap d z := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have hy := rise_le d xp hxy
  have hxz : x + 1 ≤ z := (rise_le_iff hd (by linarith) (by linarith)).mp (by linarith)
  have hyz : y ≤ z := (rise_le_iff hd yp (by linarith)).mp
    (by linarith [rise_le d xp (show x ≤ x+1 by linarith)])
  rcases le_total (y+1) z with hlong | hshort
  · exact (add_le_add_right hy _).trans (by rw [← cap_next]; exact cap_mono d (by linarith) hlong)
  have hdz : (d:ℝ)*rise d x ≤ x*(rise d z - rise d y) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h xp.le)
    rw [mul_sub, rise_next]
    exact le_of_eq (by ring)
  have hgap : rise d x ≤ (z-y)*rise d y := by
    have hh := rise_short d yp (sub_nonneg.mpr hyz) (by linarith : z-y ≤ 1)
    rw [add_sub_cancel] at hh
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < d by positivity)
    rw [← mul_assoc]
    exact hdz.trans ((mul_le_mul_of_nonneg_right hxy
      (sub_nonneg.mpr (rise_le d yp hyz))).trans hh)
  have hleft := hdz.trans (mul_le_mul_of_nonneg_right (by linarith : x ≤ z-1)
      (sub_nonneg.mpr (rise_le d yp hyz)))
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < d+1 by positivity)
  rw [mul_add, cap_mul, cap_mul]
  linarith only [hgap, hleft]

end Simplex

end ComplexGap


end Directions.Critical
