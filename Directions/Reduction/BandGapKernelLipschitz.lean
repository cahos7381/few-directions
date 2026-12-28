module

public import Directions.Reduction.BandGapKernelFit

/-!
# Uniform regularity and localization of the empirical residual
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {P : Finset ℂ} {A C p z : ℂ}

theorem empirical_lip (hp : P.Nonempty) (p z : ℂ) :
    ‖empirical P (fun q => spin (p-q)) - empirical P (fun q => spin (z-q))‖ ≤
      3 * ‖p-z‖ := by
  have hn : (0 : ℝ) < P.card := by exact_mod_cast card_pos.mpr hp
  rw [empirical, empirical, ← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast,
    div_le_iff₀ hn]
  calc
    _ ≤ ∑ _ ∈ P, 3 * ‖p-z‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
      simpa using spin_lip (p-x) (z-x)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem gap_lip (hp : P.Nonempty) (A C p z : ℂ) :
    ‖spinGap P A C p - spinGap P A C z‖ ≤ (‖A‖ + ‖C‖ + 6) * ‖p-z‖ := by
  have he : spinGap P A C p - spinGap P A C z =
      (A*(p-z) + C*conj (p-z)) - 2 *
        (empirical P (fun q => spin (p-q)) - empirical P (fun q => spin (z-q))) := by
    rw [spinGap, spinGap, map_sub]
    ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_conj, Complex.norm_ofNat]
  linarith [empirical_lip hp p z]

theorem empirical_local {w : ℂ → ℝ} {f : ℂ → ℂ} {L : ℝ}
    (hw : ∀ z ∈ P, 0 ≤ w z) (hf : ∀ z ∈ P, w z ≠ 0 → ‖f z‖ ≤ L) :
    ‖empirical P (fun z => f z * (w z : ℂ))‖ ≤
      L * ‖empirical P (fun z => (w z : ℂ))‖ := by
  have h : ‖∑ z ∈ P, f z * (w z : ℂ)‖ ≤ L * ‖∑ z ∈ P, (w z : ℂ)‖ := by
    rw [← Complex.ofReal_sum, Complex.norm_of_nonneg (sum_nonneg hw), mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun z hz => ?_)
    rw [norm_mul, Complex.norm_of_nonneg (hw z hz)]
    by_cases h : w z = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_right (hf z hz h) (hw z hz)
  rw [empirical, empirical, norm_div, norm_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (norm_nonneg _)

end BandGap

end Directions
