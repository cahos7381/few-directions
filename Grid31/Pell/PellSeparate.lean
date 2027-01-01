/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Pell.PellBin
public import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

namespace Pell

variable {D n t A B X Y u v s w : ℤ}

theorem factor_bound (ht : t ≠ 0) (hd : n ∣ 2*t) : |t-4*n| ≤ 9*|t| := by
  have h : |n| ≤ |2*t| := by
    simpa only [Int.natCast_natAbs] using
      (Int.ofNat_le.mpr (Int.natAbs_le_of_dvd_ne_zero hd
        (mul_ne_zero (by decide) ht)))
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)] at h
  calc
    _ ≤ |t| + |4*n| := abs_sub _ _
    _ ≤ 9*|t| := by rw [abs_mul,abs_of_pos (by decide : (0:ℤ) < 4)]; omega

theorem gap_est (hn : n ≠ 0) (hD : D ≠ 0)
    (hd : n ∣ 2*t) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hu : 16*A ≤ X) (hv : 16*B ≤ Y)
    (hl : t*X = (t-4*n)*(D*B)) (hr : t*(D*Y) = (t-4*n)*A) :
    A = 0 ∧ B = 0 := by
  by_cases ht : t = 0
  · have he : t-4*n ≠ 0 := by omega
    have hl' := (mul_eq_zero.mp (hl.symm.trans (by rw [ht,zero_mul]))).resolve_left he
    have hr' := (mul_eq_zero.mp (hr.symm.trans (by rw [ht,zero_mul]))).resolve_left he
    exact ⟨hr', (mul_eq_zero.mp hl').resolve_left hD⟩
  have hp := abs_pos.mpr ht
  have h0 : 0 ≤ X := by omega
  have h1 : 0 ≤ Y := by omega
  have h₂ : X ≤ 9*(|D| * B) := by
    apply le_of_mul_le_mul_left _ hp
    calc
      |t| * X = |t*X| := by rw [abs_mul,abs_of_nonneg h0]
      _ = |t-4*n| * (|D| * B) := by rw [hl,abs_mul,abs_mul,abs_of_nonneg hb]
      _ ≤ 9*|t| * (|D| * B) := mul_le_mul_of_nonneg_right (factor_bound ht hd) (by positivity)
      _ = _ := by ring
  have h₃ : |D| * Y ≤ 9*A := by
    apply le_of_mul_le_mul_left _ hp
    calc
      |t| * (|D| * Y) = |t*(D*Y)| := by rw [abs_mul,abs_mul,abs_of_nonneg h1]
      _ = |t-4*n| * A := by rw [hr,abs_mul,abs_of_nonneg ha]
      _ ≤ 9*|t| * A := mul_le_mul_of_nonneg_right (factor_bound ht hd) ha
      _ = _ := by ring
  have h₄ := mul_le_mul_of_nonneg_left hv (abs_nonneg D)
  have h₅ : |D| * B = 0 := by linarith
  rw [h₅] at h₂
  exact ⟨by omega,(mul_eq_zero.mp h₅).resolve_left (abs_ne_zero.mpr hD)⟩

/-- A single sign and dyadic test works for all signs of D and n,
including split norm forms. -/
theorem separated (hn : n ≠ 0) (hD : D ≠ 0)
    (h : u^2-D*v^2=n) (h' : s^2-D*w^2=n) (hd : n ∣ 4*(u*s-D*v*w))
    (hx : band u = band s) (hy : band v = band w) :
    u = s ∧ v = w := by
  let t := (u-s)^2-D*(v-w)^2
  have hd' : n ∣ 2*t := by
    have he : 2*t = 4*n - 4*(u*s-D*v*w) := by
      unfold t
      linear_combination 2*h + 2*h'
    rw [he]
    exact dvd_sub (dvd_mul_left _ _) hd
  have hl : t*(u+s)^2 = (t-4*n)*(D*(v-w)^2) := by
    unfold t
    linear_combination (u^2-s^2+D*(v^2-w^2))*(h - h') - 2*D*(v-w)^2*(h+h')
  have hr : t*(D*(v+w)^2) = (t-4*n)*(u-s)^2 := by
    unfold t
    linear_combination (u^2-s^2+D*(v^2-w^2))*(h-h') - 2*(u-s)^2*(h+h')
  obtain ⟨ha,hb⟩ := gap_est hn hD hd' (sq_nonneg _) (sq_nonneg _)
    (band_sq hx) (band_sq hy) hl hr
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ha), sub_eq_zero.mp (sq_eq_zero_iff.mp hb)⟩

end Pell

end Directions.Grid
