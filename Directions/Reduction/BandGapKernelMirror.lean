module

public import Directions.Reduction.BandGapKernelLinear

/-!
# The reflection residual and the unique tangent of a circle
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

/-- If two points are on the same circle, the first and the chord determine the second. -/
theorem circle_mirror {p z : ℂ} (h : z ≠ p) (hr : ‖z‖ = ‖p‖) :
    z = -code (z-p) * conj p := by
  have hn : conj (z-p) ≠ 0 := by simpa only [map_ne_zero] using sub_ne_zero.mpr h
  have he : z * conj z = p * conj p := by
    rw [mul_conj, mul_conj, normSq_eq_norm_sq, normSq_eq_norm_sq, hr]
  apply mul_right_cancel₀ hn
  rw [mul_right_comm (-code (z-p)), neg_mul, code_cancel, map_sub]
  linear_combination he

theorem mirror_product (p z : ℂ) :
    code (p-z) * conj p * conj z =
      code (p-z) * conj p ^ 2 - p * conj p + z * conj p := by
  have h := code_cancel (p-z)
  rw [map_sub] at h
  linear_combination -conj p * h

theorem mirror_square {p z : ℂ} (h : z ≠ p) :
    ‖z + code (p-z) * conj p‖ ^ 2 =
      ‖z‖ ^ 2 - ‖p‖ ^ 2 + 2 * (z * conj p).re + 2 * (code (p-z) * conj p ^ 2).re := by
  rw [add_comm z, Complex.sq_norm, normSq_add, ← Complex.sq_norm, ← Complex.sq_norm, norm_mul,
    code_norm (sub_ne_zero.mpr h.symm), norm_conj, mirror_product,
    add_re, sub_re, mul_conj p, ofReal_re, normSq_eq_norm_sq]
  ring

/-- A circle has at most one limiting chord direction at any one of its points. -/
theorem circle_unique {S : Set ℂ} {p e : ℂ}
    (hr : ∀ z ∈ S, ‖z‖ = ‖p‖) (he : SecantLimit S p e) :
    p = -e * conj p := by
  obtain ⟨x, hS, hx, hxp, hxe⟩ := he
  apply tendsto_nhds_unique hxp
  refine Tendsto.congr' (Eventually.of_forall fun n => ?_) (hxe.neg.mul_const (conj p))
  exact (circle_mirror (hx n) (hr _ (hS n))).symm

theorem circle_not_two {S : Set ℂ} {p : ℂ}
    (hr : ∀ z ∈ S, ‖z‖ = ‖p‖) (ht : TwoLimits S p) : False := by
  obtain ⟨e, f, hef, he, hf⟩ := ht
  have hn : p ≠ 0 := by
    intro hp
    obtain ⟨x, hS, hx, _⟩ := he
    exact hx 0 (by simpa [hp] using hr _ (hS 0))
  have h := (circle_unique hr he).symm.trans (circle_unique hr hf)
  exact hef (neg_injective (mul_right_cancel₀ (by simpa using hn : conj p ≠ 0) h))

end BandGap

end Directions
