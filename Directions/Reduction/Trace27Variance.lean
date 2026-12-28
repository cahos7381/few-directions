module

public import Directions.Reduction.Trace27Near

/-!
# Testing imbalances with signed kernels supported away from the diagonal
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

variable {S : Set (Measure ℝ)} {γ μ : Measure ℝ} {R C c ε δ h : ℝ}

/-- The two positive squares are truncated at the diagonal. The negative
cross term is unchanged because the half-lines are already separated. -/
def cutVariance (γ : Measure ℝ) (p : CutPair) (h : ℝ) (μ : Measure ℝ) :=
  rightMass p γ ^ 2 * apartSquare h μ (Iic (lo p)) +
    leftMass p γ ^ 2 * apartSquare h μ (Ioi (hi p)) -
      2 * pairMass p γ * pairMass p μ

theorem pairMass_nn (p : CutPair) (μ : Measure ℝ) : 0 ≤ pairMass p μ :=
  mul_nonneg (leftMass_nn _ _) (rightMass_nn _ _)

theorem imbalance_square (γ μ : Measure ℝ) (p : CutPair) :
    imbalance γ p μ ^ 2 =
      rightMass p γ ^ 2 * leftMass p μ ^ 2 + leftMass p γ ^ 2 * rightMass p μ ^ 2 -
        2 * pairMass p γ * pairMass p μ := by
  unfold imbalance pairMass
  ring

theorem cutVariance_low (γ μ : Measure ℝ) (p : CutPair) (h : ℝ) :
    -(2 * pairMass p γ * pairMass p μ) ≤ cutVariance γ p h μ := by
  have h₁ := mul_nonneg (sq_nonneg (rightMass p γ)) (apartSquare_nn h μ (Iic (lo p)))
  have h₂ := mul_nonneg (sq_nonneg (leftMass p γ)) (apartSquare_nn h μ (Ioi (hi p)))
  unfold cutVariance
  linarith

theorem cutVariance_high (γ μ : Measure ℝ) [IsFiniteMeasure μ] (p : CutPair) (h : ℝ) :
    cutVariance γ p h μ ≤ imbalance γ p μ ^ 2 := by
  rw [imbalance_square]
  exact sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left (apartSquare_le _ _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (apartSquare_le _ _ _) (sq_nonneg _))) le_rfl

theorem cutVariance_self (γ : Measure ℝ) [IsFiniteMeasure γ] (p : CutPair) (h : ℝ) :
    cutVariance γ p h γ ≤ 0 := by
  simpa only [imbalance, mul_comm (rightMass p γ), sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] using cutVariance_high γ γ p h

def varianceCost (γ : Measure ℝ) (p : CutPair) :=
  1 + (rightMass p γ ^ 2 + leftMass p γ ^ 2)

theorem varianceCost_pos (γ : Measure ℝ) (p : CutPair) : 0 < varianceCost γ p :=
  add_pos_of_pos_of_nonneg zero_lt_one (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem cutVariance_error (γ μ : Measure ℝ) [IsFiniteMeasure μ] (p : CutPair) (h : ℝ) :
    imbalance γ p μ ^ 2 - cutVariance γ p h μ ≤ varianceCost γ p * nearMass h μ := by
  have h₁ := mul_le_mul_of_nonneg_left (apartSquare_error h μ
    (measurableSet_Iic (a := lo p))) (sq_nonneg (rightMass p γ))
  have h₂ := mul_le_mul_of_nonneg_left (apartSquare_error h μ
    (measurableSet_Ioi (a := hi p))) (sq_nonneg (leftMass p γ))
  have h₃ : 0 ≤ nearMass h μ := measureReal_nonneg
  rw [imbalance_square]
  simp only [leftMass, rightMass, lineCDF] at h₁ h₂
  unfold cutVariance varianceCost leftMass rightMass lineCDF
  linarith only [h₁, h₂, h₃]

theorem marked_variance (hs : TestedBox S R C) (hw : WindowScreen S)
    (γ : Measure ℝ) (p w : CutPair) (hc : 0 < c) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ ∈ marked S w c, ∀ h : ℝ, h < δ →
      imbalance γ p μ ^ 2 - cutVariance γ p h μ ≤ ε := by
  have hp := varianceCost_pos γ p
  obtain ⟨δ, hd, hu⟩ := marked_near hs hw w hc (div_pos he hp)
  refine ⟨δ, hd, ?_⟩
  intro μ hμ h hh
  have := (hs μ hμ.1).1
  exact (cutVariance_error γ μ p h).trans
    ((mul_le_mul_of_nonneg_left (hu μ hμ h hh) hp.le).trans_eq (mul_div_cancel₀ ε hp.ne'))

theorem uniform_variance (hs : TestedBox S R C) (hw : WindowScreen S)
    (γ : Measure ℝ) (p w : CutPair) (hc : 0 < c) (he : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧
      (∀ μ ∈ S, -ε ≤ cutVariance γ p h μ) ∧
      (∀ μ ∈ marked S w c, imbalance γ p μ ^ 2 - ε ≤ cutVariance γ p h μ) := by
  let m := ε / (2 * pairMass p γ + 1)
  have hM := pairMass_nn p γ
  have hM' : 0 < 2 * pairMass p γ + 1 := by positivity
  obtain ⟨d₁, h₁, hu⟩ := marked_variance hs hw γ p w hc he
  obtain ⟨d₂, h₂, hv⟩ := marked_variance hs hw γ p p (show 0 < m from div_pos he hM') he
  let h := min d₁ d₂ / 2
  have hmin : h < min d₁ d₂ := half_lt_self (lt_min h₁ h₂)
  refine ⟨h, by unfold h; positivity, ?_, ?_⟩
  · intro μ hμ
    by_cases ht : m ≤ pairMass p μ
    · have he' := hv μ ⟨hμ, ht⟩ h (hmin.trans_le (min_le_right _ _))
      linarith only [he', sq_nonneg (imbalance γ p μ)]
    have hh := (lt_div_iff₀ hM').mp (not_le.mp ht)
    linarith only [hh, cutVariance_low γ μ p h, pairMass_nn p μ]
  · intro μ hμ
    linarith only [hu μ hμ h (hmin.trans_le (min_le_left _ _))]

end Trace
end Directions
