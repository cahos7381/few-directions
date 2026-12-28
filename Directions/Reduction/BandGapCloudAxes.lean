module

public import Directions.Reduction.BandGapCloudProjection

/-!
# A real affine change of axes that centers and preserves horizontal ordering
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Wiring Wiring.Sectors

variable {S : Finset ℂ} {p q : ℂ} {c a b : ℝ}

theorem triangular_axes (S : Finset ℂ) (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    ∃ F : PlaneMap, (∀ p, (F p).re = a * horiz S p) ∧
      ∀ p, (F p).im = b * residual S c p := by
  let s := -a * averageAt S Complex.re
  let t := b * (c * averageAt S Complex.re - averageAt S Complex.im)
  have hd : a * b - 0 * (-b*c) ≠ 0 := by
    rw [zero_mul, sub_zero]
    positivity
  refine ⟨changeAxes a 0 (-b*c) b s t hd, ?_, ?_⟩
  · intro p
    rw [changeAxes_re, horiz]
    unfold s
    ring
  intro p
  rw [changeAxes_im, residual, vert, horiz]
  unfold t
  ring

theorem preserve_separation (hs : Regular S) (ha : 0 < a)
    {F : PlaneMap} (hf : ∀ p, (F p).re = a * horiz S p) :
    Regular (S.image F) := by
  refine ⟨hs.gen.image_affine F, ?_⟩
  intro x hx y hy h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  rw [hf, hf] at h
  exact congrArg F (hs.sep hp hq (sub_left_inj.mp (mul_left_cancel₀ ha.ne' h)))

theorem image_coordinates {F : PlaneMap} {c : ℝ} (u : ℂ)
    (hf : ∀ p, (F p).re = a * horiz S p)
    (hg : ∀ p, (F p).im = b * residual S c p) (p : ℂ) :
    det u (F p) = u.re * (b * residual S c p) - u.im * (a * horiz S p) := by
  rw [det, hf, hg]

theorem image_center (hs : S.Nonempty) {F : PlaneMap} (u : ℂ)
    (hf : ∀ p, (F p).re = a * horiz S p)
    (hg : ∀ p, (F p).im = b * residual S c p) :
    ∑ z ∈ S.image F, det u z = 0 := by
  rw [sum_image F.injective.injOn]
  simp_rw [image_coordinates u hf hg]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
    residual_sum hs, horiz_sum hs]
  simp

end BandGap

end Directions
