module

public import Directions.Occupancy.GeometricIff

/-!
# Orthogonal rigidity of an affine map sending five circle points to the circle

In the application the origin is distinguished by being the only non-vertex.
The real linear part therefore acts by rotation or reflection.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Symmetry

def rotation (c : ℂ) : PlaneMap :=
  if hc : c ≠ 0 then multiplyBy c hc else AffineEquiv.refl _ _

def reflection (c : ℂ) : PlaneMap :=
  conjAe.toLinearEquiv.toAffineEquiv.trans (rotation c)

theorem rotation_apply {c : ℂ} (hc : c ≠ 0) (z : ℂ) : rotation c z = c * z := by
  simp [rotation, hc]

theorem reflection_apply {c : ℂ} (hc : c ≠ 0) (z : ℂ) : reflection c z = c * conj z :=
  rotation_apply hc _

@[simp] theorem rotation_one : rotation 1 = AffineEquiv.refl _ _ := by
  ext z
  rw [rotation_apply one_ne_zero, one_mul]
  rfl

theorem axes (F : PlaneMap) (hf : F 0 = 0) (z : ℂ) :
    F z = z.re • F 1 + z.im • F I := by
  have he (t : ℂ) : F.linear t = F t := by rw [affine_linear F t, hf, add_zero]
  rw [affine_coords F z, he 1, he I, hf, add_zero]

theorem quadratic_image (F : PlaneMap) (hf : F 0 = 0) {z : ℂ} (hu : ‖F z‖ = 1) :
    normSq (F 1) * z.re ^ 2 +
      (2 * (F 1).re * (F I).re + 2 * (F 1).im * (F I).im) * z.re * z.im +
      normSq (F I) * z.im ^ 2 + 0 * z.re + 0 * z.im + (-1) = 0 := by
  have he : normSq (z.re • F 1 + z.im • F I) = 1 := by
    rw [← axes F hf, normSq_eq_norm_sq, hu, one_pow]
  simp only [normSq_apply, add_re, add_im, smul_re, smul_im, smul_eq_mul] at he ⊢
  linear_combination he

theorem perpendicular_unit {x y : ℂ} (hx : normSq x = 1) (hy : normSq y = 1)
    (hp : 2 * x.re * y.re + 2 * x.im * y.im = 0) : y = x * I ∨ y = x * -I := by
  have ha : (y * conj x).re = 0 := by
    rw [mul_re, conj_re, conj_im]; linarith
  have hb : (y * conj x).im ^ 2 = 1 ^ 2 := by
    have he : normSq (y * conj x) = 1 := by
      rw [map_mul, normSq_conj, hy, hx, mul_one]
    rw [normSq_apply, ha, zero_mul, zero_add] at he
    rwa [sq, one_pow]
  have hc : x * (y * conj x) = y := by
    rw [mul_left_comm, mul_conj, hx, ofReal_one, mul_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb with hi | hi
  · left
    rw [← show y * conj x = I from Complex.ext ha hi, hc]
  · right
    have he : y * conj x = -I := by apply Complex.ext <;> simp [ha, hi]
    rw [← he, hc]

theorem orthogonal {S : Finset ℂ} (F : PlaneMap) (hf : F 0 = 0)
    (hc : 5 ≤ S.card) (hu : ∀ z ∈ S, ‖z‖ = 1) (hv : ∀ z ∈ S, ‖F z‖ = 1) :
    F = rotation (F 1) ∨ F = reflection (F 1) := by
  obtain ⟨hab, hb, _, _, ha⟩ := circle_unique hc hu
    (fun z hz => quadratic_image F hf (hv z hz))
  have h1 : normSq (F 1) = 1 := by linarith
  have hi : normSq (F I) = 1 := hab.symm.trans h1
  have hn : F 1 ≠ 0 := hf ▸ F.injective.ne one_ne_zero
  rcases perpendicular_unit h1 hi hb with he | he
  · left
    ext t
    rw [rotation_apply hn, axes F hf t, he, real_smul, real_smul]
    calc
      _ = F 1 * (t.re + t.im * I) := by ring
      _ = _ := by rw [re_add_im]
  · right
    ext t
    rw [reflection_apply hn, axes F hf t, he, real_smul, real_smul]
    calc
      _ = F 1 * ((conj t).re + (conj t).im * I) := by
        rw [conj_re, conj_im, ofReal_neg]; ring
      _ = _ := by rw [re_add_im]

end Symmetry
end Directions
