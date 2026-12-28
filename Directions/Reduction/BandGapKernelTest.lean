module

public import Directions.Reduction.BandGapKernelProject

/-!
# Real and imaginary tests of the first variation
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

/-- A scalar weight and the cube of a unit direction. -/
def lifted (u : ℂ) (w : ℂ → ℝ) (p : ℂ) : ℂ := u ^ 3 * (w p : ℂ)

def projectedPair (u : ℂ) (w : ℂ → ℝ) (e : ℂ × ℂ) : ℂ :=
  ((along u e.1 - along u e.2 : ℝ) : ℂ) * (lifted u w e.1 - lifted u w e.2)

def kernelPair (w : ℂ → ℝ) (e : ℂ × ℂ) : ℂ :=
  spin (e.1 - e.2) * ((w e.1 : ℂ) - w e.2)

def testSum (P V : Finset ℂ) (E : ℂ → Finset (ℂ × ℂ)) (M : ℂ → ℝ)
    (ε : ℝ) (U : ℂ → ℂ) (w : ℂ → ℝ) : ℂ :=
  ∑ d ∈ V, ((2*M d : ℝ) : ℂ) *
      (∑ p ∈ P, (along (U d) p : ℂ) * lifted (U d) w p) -
    ∑ d ∈ V, ((1-ε : ℝ) : ℂ) * (∑ e ∈ E d, projectedPair (U d) w e)

variable {P V : Finset ℂ} {E : ℂ → Finset (ℂ × ℂ)} {M : ℂ → ℝ}
    {ε : ℝ} {U : ℂ → ℂ} {w : ℂ → ℝ}

theorem testSum_re : (testSum P V E M ε U w).re =
    first P V E M ε (base U) (fun d p => (lifted (U d) w p).re) := by
  simp only [testSum, first, mixed, base, projectedPair, sub_re,
    re_sum, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sum_sub_distrib]

theorem testSum_im : (testSum P V E M ε U w).im =
    first P V E M ε (base U) (fun d p => (lifted (U d) w p).im) := by
  simp only [testSum, first, mixed, base, projectedPair, sub_im,
    im_sum, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, sum_sub_distrib]

theorem testSum_bound {D : ℝ}
    (hu : Supports V U) (hw : ∀ p ∈ P, |w p| ≤ 1)
    (hv : ∀ Z, (∀ d ∈ V, ∀ p ∈ P, |Z d p| ≤ 1) →
      (first P V E M ε (base U) Z)^2 ≤ D) :
    ‖testSum P V E M ε U w‖ ≤ 2 * Real.sqrt D := by
  have h : ∀ d ∈ V, ∀ p ∈ P, ‖lifted (U d) w p‖ ≤ 1 := by
    intro d hd p hp
    rw [lifted, norm_mul, norm_pow, (hu d hd).1, one_pow, one_mul, norm_real, Real.norm_eq_abs]
    exact hw p hp
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [two_mul, testSum_re, testSum_im]
  apply add_le_add
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hv _ fun d hd p hp => (abs_re_le_norm _).trans (h d hd p hp))
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hv _ fun d hd p hp => (abs_im_le_norm _).trans (h d hd p hp))

end BandGap

end Directions
