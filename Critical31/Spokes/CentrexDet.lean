/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Fan.IndexedSpokes

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

variable (x y z : ℂ) (a b : ℝ)

theorem det_add_left : det (x + y) z = det x z + det y z := by
  simp only [det, Complex.add_re, Complex.add_im]
  ring
theorem det_add_right : det x (y + z) = det x y + det x z := by
  simp only [det, Complex.add_re, Complex.add_im]
  ring
theorem det_sub_left : det (x - y) z = det x z - det y z := by
  simp only [det, Complex.sub_re, Complex.sub_im]
  ring
theorem det_sub_right : det x (y - z) = det x y - det x z := by
  simp only [det, Complex.sub_re, Complex.sub_im]
  ring
theorem det_smul_left : det (a • x) y = a * det x y := by
  simp only [det, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring
theorem det_smul_right : det x (a • y) = a * det x y := by
  simp only [det, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring
theorem det_neg_left : det (-x) y = -det x y := by
  simp only [det, Complex.neg_re, Complex.neg_im]
  ring
theorem det_neg_right : det x (-y) = -det x y := by
  simp only [det, Complex.neg_re, Complex.neg_im]
  ring
theorem det_swap : det y x = -det x y := by unfold det; ring
@[simp] theorem det_self : det x x = 0 := by unfold det; ring
theorem det_lin : det (a • x + b • y) z = a * det x z + b * det y z := by
  simp only [det_add_left, det_smul_left]

theorem decompose (h : det x y ≠ 0) :
    z = (det z y / det x y) • x + (det x z / det x y) • y := by
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im, smul_eq_mul] <;>
    field_simp <;> unfold det <;> ring

theorem smul_add_inj {x y : ℂ} {a b c d : ℝ} (h : det x y ≠ 0)
    (he : a • x + b • y = c • x + d • y) : a = c ∧ b = d := by
  have h₁ := congrArg (fun w => det w y) he
  have h₂ := congrArg (fun w => det x w) he
  simp only [det_add_left, det_add_right, det_smul_left, det_smul_right,
    det_self, mul_zero, zero_add, add_zero] at h₁ h₂
  exact ⟨mul_right_cancel₀ h h₁, mul_right_cancel₀ h h₂⟩

end Directions.Critical
