module

public import Directions.Reduction.Trace27Variance

/-!
# Extracting simultaneous finite-test accuracy from a single scalar average
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

variable {S : Set (Measure ℝ)} {γ μ : Measure ℝ} {R C L ε : ℝ} {w : CutPair}

def score (γ : Measure ℝ) (w : CutPair) (F : Finset CutPair) (h : CutPair → ℝ)
    (t : ℝ) (μ : Measure ℝ) : ℝ :=
  pairMass w μ - t * ∑ p ∈ F, cutVariance γ p (h p) μ

/-- Only scalar averages of fixed off-diagonal kernels are needed.
For each finite combination the ordinary slice and label may be different. -/
def Approximates (S : Set (Measure ℝ)) (L : ℝ) (γ : Measure ℝ) (w : CutPair) : Prop :=
  ∀ (F : Finset CutPair) (h : CutPair → ℝ), (∀ p ∈ F, 0 < h p) →
    ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε →
    ∃ μ ∈ S, ∃ l : ℝ, |l-L| ≤ ε ∧ RationalTests l μ ∧
      score γ w F h t γ - ε ≤ score γ w F h t μ

theorem score_self [IsFiniteMeasure γ] (F : Finset CutPair) (h : CutPair → ℝ)
    (w : CutPair) {t : ℝ} (ht : 0 < t) : pairMass w γ ≤ score γ w F h t γ := by
  have h₀ := Finset.sum_nonpos (s := F) (fun p _ => cutVariance_self γ p (h p))
  unfold score
  linarith only [mul_nonpos_of_nonneg_of_nonpos ht.le h₀]

theorem select_finite [IsFiniteMeasure γ] (hs : TestedBox S R C) (hw : WindowScreen S)
    (ha : Approximates S L γ w) (hwg : 0 < pairMass w γ) (F : Finset CutPair)
    (he : 0 < ε) (he' : ε ≤ pairMass w γ / 2) :
    ∃ μ ∈ marked S w (pairMass w γ / 2), ∃ l : ℝ,
      |l-L| ≤ ε ∧ RationalTests l μ ∧ pairMass w γ - ε ≤ pairMass w μ ∧
      ∀ p ∈ F, imbalance γ p μ ^ 2 ≤ ε := by
  let B := pairBound C w ^ 2
  have hB : 0 ≤ B := sq_nonneg _
  let t := (B + ε) / ε
  have ht : 0 < t := div_pos (add_pos_of_nonneg_of_pos hB he) he
  let d := ε / 2 / (t * (F.card + 1 : ℝ))
  have hd : 0 < d := by unfold d; positivity
  have hdt : t * ((F.card : ℝ) * d) ≤ ε / 2 := by
    have heq : d * (t * (F.card + 1 : ℝ)) = ε / 2 := div_mul_cancel₀ _ (by positivity)
    linarith only [heq, mul_nonneg ht.le hd.le]
  choose h hh hu hv using fun p => uniform_variance hs hw γ p w (half_pos hwg) hd
  obtain ⟨μ, hμ, l, hl, hr, hscore⟩ := ha F h (fun p _ => hh p) t ht (ε / 2) (half_pos he)
  have hgain : pairMass w γ - ε / 2 ≤ score γ w F h t μ :=
    (sub_le_sub (score_self F h w ht) le_rfl).trans hscore
  unfold score at hgain
  have hlo := Finset.sum_le_sum (s := F) (fun p _ => hu p μ hμ)
  rw [Finset.sum_const, nsmul_eq_mul] at hlo
  have hmark : pairMass w γ - ε ≤ pairMass w μ := by
    linarith only [hgain, hdt, mul_le_mul_of_nonneg_left hlo ht.le]
  have hmarked : μ ∈ marked S w (pairMass w γ / 2) := ⟨hμ, by linarith only [hmark, he']⟩
  refine ⟨μ, hmarked, l, hl.trans (by linarith), hr, hmark, ?_⟩
  intro p hp
  have hnear := Finset.sum_le_sum (s := F) (fun q _ => hv q μ hmarked)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hnear
  have hsingle := Finset.single_le_sum (f := fun q => imbalance γ q μ ^ 2)
    (fun _ _ => sq_nonneg _) hp
  have hbudget : t * ε = B + ε := div_mul_cancel₀ _ he.ne'
  have hcap : pairMass w μ ≤ B := hs.pair_le hμ w
  apply le_of_mul_le_mul_left _ ht
  linarith only [hbudget, hcap, hgain, hdt, hwg,
    mul_le_mul_of_nonneg_left hnear ht.le, mul_le_mul_of_nonneg_left hsingle ht.le]

end Trace
end Directions
