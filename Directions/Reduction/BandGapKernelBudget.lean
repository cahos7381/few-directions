module

public import Directions.Reduction.BandGapKernelSum

/-!
# The finite budget applied to scalar tests of the cubic angular kernel
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {P V : Finset ℂ} {E : ℂ → Finset (ℂ × ℂ)} {M : ℂ → ℝ}
    {t q ε B : ℝ} {U : ℂ → ℂ} {w : ℂ → ℝ}

/-- Normalized error in detecting the two coefficients by real scalar tests. -/
def discrepancy (t q ε B c : ℝ) :=
  2 * Real.sqrt (2*c * (2*c - (1-ε)*((1-q^2)*(4-t^2)))) + ((6*q + 2*ε) * B + 2*t)

theorem scaled_deficit (c : ℝ) :
    Real.sqrt (2 * (c*P.card) * P.card * remainder P (c*P.card) t q ε) =
    Real.sqrt (2*c * (2*c - (1-ε)*((1-q^2)*(4-t^2)))) * (P.card : ℝ)^2 := by
  rw [show 2 * (c*P.card) * P.card * remainder P (c*P.card) t q ε =
    2*c * (2*c - (1-ε)*((1-q^2)*(4-t^2))) * ((P.card : ℝ)^2)^2 by
      unfold remainder
      ring, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]

theorem kernel_budget {c : ℝ} (hn : Isotropic P) (h : System P V E M t (2*q) ε)
    (hu : Supports V U) (hb : ∑ d ∈ V, M d ≤ c*P.card)
    (hdiam : ∀ p ∈ P, ∀ z ∈ P, ‖p-z‖ ≤ B) (hB : 0 ≤ B)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hq : 0 ≤ q) (hq' : q^2 ≤ 1) (ht : 0 ≤ t)
    (hw : ∀ p ∈ P, |w p| ≤ 1) :
    ‖sideSum P V M U w - ∑ e ∈ P ×ˢ P, kernelPair w e‖ ≤
      discrepancy t q ε B c * (P.card : ℝ)^2 := by
  have h₁ := testSum_bound hu hw (variation_allowance hn h ht hq' he' hb hu)
  rw [scaled_deficit] at h₁
  have h₂ := long_error h hu hw hdiam he he' hq hB
  have h₃ := short_error hw ht
  have heq : sideSum P V M U w - ∑ e ∈ P ×ˢ P, kernelPair w e =
      testSum P V E M ε U w +
        ((groupSum V E ε U w - ∑ e ∈ long P t, kernelPair w e) -
          ((∑ e ∈ P ×ˢ P, kernelPair w e) - ∑ e ∈ long P t, kernelPair w e)) := by
    change _ = sideSum P V M U w - groupSum V E ε U w + _
    abel
  rw [heq, discrepancy, add_mul, add_mul, mul_assoc]
  exact norm_add_le_of_le h₁ (norm_sub_le_of_le h₂ h₃)

end BandGap

end Directions
