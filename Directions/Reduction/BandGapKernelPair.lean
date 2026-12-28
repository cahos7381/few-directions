module

public import Directions.Reduction.BandGapKernelTest

/-!
# Uniform discrepancy on a projected edge
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {P V : Finset ℂ} {E : ℂ → Finset (ℂ × ℂ)} {M : ℂ → ℝ}
    {t q ε B : ℝ} {U : ℂ → ℂ} {w : ℂ → ℝ}

variable {u : ℂ} {e : ℂ × ℂ}

theorem weight_diff (h₁ : |w e.1| ≤ 1) (h₂ : |w e.2| ≤ 1) :
    ‖(w e.1 : ℂ) - w e.2‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

theorem pair_bound (h₁ : |w e.1| ≤ 1) (h₂ : |w e.2| ≤ 1) :
    ‖kernelPair w e‖ ≤ 2 * ‖e.1-e.2‖ := by
  rw [kernelPair, norm_mul, spin_norm, mul_comm]
  exact mul_le_mul_of_nonneg_right (weight_diff h₁ h₂) (norm_nonneg _)

theorem pair_projected (hu : ‖u‖ = 1)
    (ha : dist (code u) (code (e.1-e.2)) ≤ 2*q)
    (h₁ : |w e.1| ≤ 1) (h₂ : |w e.2| ≤ 1) :
    ‖projectedPair u w e - kernelPair w e‖ ≤ 6*q*‖e.1-e.2‖ := by
  have he : projectedPair u w e - kernelPair w e =
      ((along u (e.1-e.2) : ℂ) * u ^ 3 - spin (e.1-e.2)) * ((w e.1 : ℂ) - w e.2) := by
    simp only [projectedPair, kernelPair, lifted, along, det_diff]
    ring
  rw [he, norm_mul]
  have hb := (norm_nonneg _).trans (along_error hu ha)
  refine (mul_le_mul (along_error hu ha) (weight_diff h₁ h₂) (norm_nonneg _) hb).trans ?_
  exact le_of_eq (by ring)

theorem pair_error (hu : ‖u‖ = 1)
    (ha : dist (code u) (code (e.1-e.2)) ≤ 2*q)
    (h₁ : |w e.1| ≤ 1) (h₂ : |w e.2| ≤ 1)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hq : 0 ≤ q) (hl : ‖e.1-e.2‖ ≤ B) :
    ‖((1-ε : ℝ) : ℂ) * projectedPair u w e - kernelPair w e‖ ≤ (6*q + 2*ε) * B := by
  have heq : ((1-ε : ℝ) : ℂ) * projectedPair u w e - kernelPair w e =
      ((1-ε : ℝ) : ℂ) * (projectedPair u w e - kernelPair w e) - (ε : ℂ) * kernelPair w e := by
    push_cast
    ring
  rw [heq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg he,
    Real.norm_of_nonneg (sub_nonneg.mpr he')]
  calc
    _ ≤ 1 * (6*q*‖e.1-e.2‖) + ε * (2*‖e.1-e.2‖) :=
      add_le_add (mul_le_mul (sub_le_self _ he) (pair_projected hu ha h₁ h₂)
        (norm_nonneg _) zero_le_one) (mul_le_mul_of_nonneg_left (pair_bound h₁ h₂) he)
    _ = (6*q + 2*ε) * ‖e.1-e.2‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

end BandGap

end Directions
