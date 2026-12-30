module

public import Addenda.Limits.BandGapUniformDiagonal

/-!
# Projection variance under a real affine map
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {P S : Finset ℂ} {C α D β δ r : ℝ} {M N : ℕ}

/-- Pull back a scalar projection through the linear part of an affine map. -/
def dualAxis (F : PlaneMap) (u : ℂ) : ℂ :=
  ⟨det u (F.linear I), -det u (F.linear 1)⟩

theorem dual_det_linear (F : PlaneMap) (u z : ℂ) :
    det u (F.linear z) = det (dualAxis F u) z := by
  have h : z.re • (1:ℂ) + z.im • I = z := by simp [Complex.real_smul]
  conv_lhs => rw [← h,map_add,map_smul,map_smul]
  simp only [dualAxis, det, add_re, add_im, smul_re, smul_im, smul_eq_mul]
  ring

theorem dual_det (F : PlaneMap) (u z : ℂ) :
    det u (F z) = det (dualAxis F u) z + det u (F 0) := by
  have he : det u (F z - F 0) = det (dualAxis F u) z := by
    rw [affine_sub, sub_zero, dual_det_linear]
  rw [det_diff] at he
  linarith

theorem det_center (hn : Isotropic P) (u : ℂ) : ∑ z ∈ P, det u z = 0 := by
  rw [show ∑ z ∈ P, det u z = det u (∑ z ∈ P, z) by
    simp only [det, re_sum, im_sum, mul_sum, sum_sub_distrib]]
  rw [sum_first_zero hn]
  simp [det]

theorem dual_mass (hn : Isotropic P) (F : PlaneMap) (u : ℂ) :
    mass (P.image F) (det u) =
      ‖dualAxis F u‖^2 * P.card + P.card * (det u (F 0))^2 := by
  rw [mass, sum_image F.injective.injOn]
  have he (z : ℂ) : (det u (F z))^2 =
      (det (dualAxis F u) z)^2 + (2*det u (F 0)) * det (dualAxis F u) z +
        (det u (F 0))^2 := by rw [dual_det]; ring
  rw [sum_congr rfl (fun z _ => he z), sum_add_distrib, sum_add_distrib, ← mul_sum, det_center hn, mul_zero, add_zero,
    sum_const, nsmul_eq_mul]
  exact congrArg (fun x : ℝ => x + P.card * (det u (F 0))^2) (mass_all hn _)

end BandGap

end Directions
