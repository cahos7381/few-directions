module

public import Directions.Reduction.BandGapKernelBasic
public import Directions.Reduction.BandGapPower

/-!
# A cubic lift of an orthogonal projection recovers the kernel
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {d u z : ℂ} {q : ℝ}

theorem along_real (u z : ℂ) : along u z = (conj u * z).re := by
  simp only [along, det, neg_re, neg_im, I_re, I_im, mul_im, mul_re, conj_re, conj_im]
  ring

theorem along_complex (hu : ‖u‖ = 1) (z : ℂ) :
    2 * (along u z : ℂ) * u ^ 3 = code u * z + code u ^ 2 * conj z := by
  have he : conj u * u = 1 := by rw [Complex.conj_mul', hu]; norm_num
  have hd : 2 * (along u z : ℂ) = conj u * z + u * conj z := by
    rw [along_real, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.add_conj]
    simp
  rw [hd, code_unit hu]
  linear_combination (u^2*z) * he

theorem code_dual (z : ℂ) : code z * z + code z ^ 2 * conj z = 2 * spin z := by
  rw [spin]
  linear_combination code z * code_cancel z

theorem angular_error (hd : ‖d‖ = 1) (h : dist d (code z) ≤ 2*q) :
    ‖d * z + d ^ 2 * conj z - 2 * spin z‖ ≤ 6*q*‖z‖ := by
  have he : d * z + d ^ 2 * conj z - 2 * spin z =
      (d - code z) * (z + (d + code z) * conj z) := by
    rw [← code_dual]
    ring
  rw [he, norm_mul]
  have h₂ : ‖d + code z‖ ≤ 2 :=
    (norm_add_le _ _).trans (by linarith [code_bound z])
  have h₃ : ‖z + (d + code z) * conj z‖ ≤ 3 * ‖z‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_conj]
    nlinarith [mul_le_mul_of_nonneg_right h₂ (norm_nonneg z)]
  rw [dist_eq_norm] at h
  calc
    _ ≤ 2*q * (3 * ‖z‖) := mul_le_mul h h₃ (norm_nonneg _) ((norm_nonneg _).trans h)
    _ = _ := by ring

theorem along_error (hu : ‖u‖ = 1) (h : dist (code u) (code z) ≤ 2*q) :
    ‖(along u z : ℂ) * u ^ 3 - spin z‖ ≤ 3*q*‖z‖ := by
  have hn : ‖code u‖ = 1 := by rw [code_unit hu, norm_pow, hu, one_pow]
  have he := angular_error hn h
  rw [← along_complex hu, mul_assoc, ← mul_sub, norm_mul, Complex.norm_ofNat] at he
  linarith

end BandGap

end Directions
