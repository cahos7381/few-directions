module

public import Directions.Rigidity.BandGapProjectionMate

/-!
# Each short projection window is covered by two observer angle windows
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ : Measure ℂ} {γ β : Measure ℝ}
variable {A K : Set ℂ} {G : Set ℝ} {p q z : ℂ}
variable {g : ℂ → ℝ} {v w r s t u c d D ε a B M e x y : ℝ}


theorem slope_window_of_height (h₁ : 0 < |z.re-p.re|)
    (h₂ : |lineHeight v z - lineHeight v p| ≤ r * |z.re-p.re|) :
    slope p z ∈ closedBall v r := by
  rw [mem_closedBall,Real.dist_eq]
  rw [height_slope (sub_ne_zero.mp (abs_pos.mp h₁))] at h₂
  exact le_of_mul_le_mul_right h₂ h₁

theorem two_window_cover (ha : 0 < a) (hd : 0 < d) (he : |v-e| = d)
    (hm : a ≤ |q.re-p.re|) (hq : lineHeight e q = lineHeight e p) :
    {z | |lineHeight v z - lineHeight v p| ≤ a*d/4} ⊆
      (slope p ⁻¹' closedBall v (d/2)) ∪ (slope q ⁻¹' closedBall e (2*d)) := by
  intro z hz
  change |lineHeight v z - lineHeight v p| ≤ a*d/4 at hz
  rcases le_or_gt (a/2) |z.re-p.re| with h|h
  · apply Or.inl
    refine slope_window_of_height ((half_pos ha).trans_le h) ?_
    linarith [mul_le_mul_of_nonneg_left h hd.le]
  have h₁ : a/2 ≤ |z.re-q.re| := by
    have ht := abs_sub_le q.re z.re p.re
    rw [abs_sub_comm q.re z.re] at ht
    linarith
  apply Or.inr
  refine slope_window_of_height ((half_pos ha).trans_le h₁) ?_
  rw [hq]
  have h₂ := height_change p z v e
  rw [he] at h₂
  linarith [mul_lt_mul_of_pos_left h hd,mul_le_mul_of_nonneg_left h₁ hd.le,mul_pos ha hd]

theorem slope_window_bound [IsFiniteMeasure γ] (h : μ.map (slope p) ≤ γ) (v r : ℝ) :
    μ.real (slope p ⁻¹' closedBall v r) ≤ window γ v r := by
  have he := h (closedBall v r)
  rw [Measure.map_apply (slope_measurable p) measurableSet_closedBall] at he
  rw [window,← Real.closedBall_eq_Icc]
  exact ENNReal.toReal_mono (measure_ne_top _ _) he

end BandGap

end Directions
