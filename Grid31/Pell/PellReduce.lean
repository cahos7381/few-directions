/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Pell.PellCount
public import Mathlib.RingTheory.Int.Basic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

namespace Pell

/-- Choose a shear so that the first pure square has a nonzero coefficient. -/
def lead (F : Form ℤ) (k : ℤ) := F.a+F.b*k+F.c*k^2

theorem choose_lead {F : Form ℤ} (hd : F.delta ≠ 0) :
    ∃ k : ℤ, |k| ≤ 1 ∧ lead F k ≠ 0 := by
  by_contra! h
  have h₁ := h 1 (by decide)
  have h₂ := h (-1) (by decide)
  have h₀ := h 0 (by decide)
  simp [lead] at h₁ h₂ h₀
  have hb : F.b = 0 := by omega
  exact hd (by simp [Form.delta,hb,h₀])

def horiz (F : Form ℤ) (k : ℤ) (p : ℤ × ℤ) :=
  F.delta*(p.2-k*p.1) + (F.b*F.d-2*F.a*F.e) + (2*F.c*F.d-F.b*F.e)*k

def vert (F : Form ℤ) (k : ℤ) (p : ℤ × ℤ) :=
  (2*F.a+F.b*k)*p.1+(F.b+2*F.c*k)*p.2+F.d+k*F.e

def target (F : Form ℤ) (k : ℤ) := -4 * lead F k * F.disc

theorem translated (F : Form ℤ) (k : ℤ) (p : ℤ × ℤ) (h : F.val p.1 p.2 = 0) :
    horiz F k p ^ 2 - F.delta * vert F k p ^ 2 = target F k := by
  unfold horiz vert target lead Form.delta Form.disc
  unfold Form.val at h
  linear_combination -4*(F.a+F.b*k+F.c*k^2)*(F.b^2-4*F.a*F.c)*h

theorem separated_points {F : Form ℤ} {k : ℤ} (hd : F.delta ≠ 0) (hk : lead F k ≠ 0)
    {p q : ℤ × ℤ} (h : horiz F k p = horiz F k q) (v : vert F k p = vert F k q) :
    p = q := by
  have hy : p.2-k*p.1 = q.2-k*q.1 :=
    mul_left_cancel₀ hd (add_right_cancel (add_right_cancel h))
  have hx : p.1 = q.1 := by
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (2:ℤ) ≠ 0) hk)
    unfold lead
    unfold vert at v
    linear_combination v - (F.b+2*F.c*k)*hy
  rw [hx] at hy
  exact Prod.ext hx (sub_left_inj.mp hy)

theorem squarefree_part {m : ℤ} (hm : m ≠ 0) :
    ∃ e D : ℤ, e^2*D=m ∧ Squarefree D ∧ e ≠ 0 ∧ e.natAbs ≤ m.natAbs := by
  obtain ⟨e,D,he,hD⟩ := exists_sq_mul_squarefree m
  have hd : e ∣ m := by rw [← he,sq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  exact ⟨e,D,he,hD,ne_zero_of_dvd_ne_zero hm hd,Int.natAbs_le_of_dvd_ne_zero hd hm⟩

end Pell

end Directions.Grid
