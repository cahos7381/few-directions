module

public import Directions.Reduction.BandGapTangentSmall

/-!
# Quantitative estimates near the finite and infinite slope charts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

theorem chord_bound (z w : ℂ) :
    ‖code z - code w‖ * ‖z‖ ≤ 2 * ‖z-w‖ := by
  have he : (code z - code w) * conj z = (z-w) - code w * conj (z-w) := by
    rw [sub_mul, code_cancel, map_sub, mul_sub, code_cancel]
    ring
  rw [← norm_conj z, ← norm_mul, he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_conj, two_mul]
  exact add_le_add_right (by simpa using mul_le_mul_of_nonneg_right (code_bound w) (norm_nonneg (z-w))) _

theorem chart_chord (x y : ℝ) :
    dist (wrap x) (wrap y) ≤ 2 * |x-y| := by
  have hn : (1:ℝ) ≤ ‖Directions.axis x‖ := by
    simpa using abs_re_le_norm (Directions.axis x)
  have hh : ‖Directions.axis x - Directions.axis y‖ = |x-y| := by
    rw [show Directions.axis x - Directions.axis y = ((x-y:ℝ):ℂ) * I by
      unfold Directions.axis
      push_cast
      ring, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  rw [dist_eq_norm, wrap, wrap, ← hh]
  exact (le_mul_of_one_le_right (norm_nonneg _) hn).trans (chord_bound _ _)

theorem chart_tail (x : ℝ) :
    dist (wrap x) (-1) * |x| ≤ 2 := by
  have hx : |x| ≤ ‖Directions.axis x‖ := by simpa using abs_im_le_norm (Directions.axis x)
  refine (mul_le_mul_of_nonneg_left hx (dist_nonneg (x := wrap x) (y := -1))).trans ?_
  have he : (code (Directions.axis x) + 1) * conj (Directions.axis x) = 2 := by
    rw [add_mul, one_mul, code_cancel, Complex.add_conj]
    simp
  rw [dist_eq_norm, sub_neg_eq_add, wrap, ← norm_conj (Directions.axis x),
    ← norm_mul, he, Complex.norm_ofNat]

end BandGap

end Directions
