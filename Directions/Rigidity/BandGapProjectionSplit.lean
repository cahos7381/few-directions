module

public import Directions.Rigidity.BandGapProjectionExtra

/-!
# Every contributing distant pair belongs to the exact or excess partner class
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


def distantPairs (K : Set ℂ) (a : ℝ) :=
  {w : ℂ × ℂ | w.1 ∈ K ∧ w.2 ∈ K ∧ a ≤ |w.2.re-w.1.re|}

def distantSlopes (μ : Measure ℂ) (K : Set ℂ) (a : ℝ) :=
  ((μ.prod μ).restrict (distantPairs K a)).map (fun w => slope w.1 w.2)

theorem distant_finite (μ : Measure ℂ) [IsFiniteMeasure μ] (K : Set ℂ) (a : ℝ) :
    IsFiniteMeasure (distantSlopes μ K a) := by
  unfold distantSlopes
  infer_instance

theorem distant_le_pair (μ : Measure ℂ) (K : Set ℂ) (a : ℝ) :
    distantSlopes μ K a ≤ pairSlopes μ :=
  Measure.map_mono Measure.restrict_le_self slope_joint_measurable

theorem distant_apply (μ : Measure ℂ) (K : Set ℂ) (a : ℝ)
    {S : Set ℝ} (hs : MeasurableSet S) :
    distantSlopes μ K a S =
      μ.prod μ ((fun w => slope w.1 w.2) ⁻¹' S ∩ distantPairs K a) := by
  rw [distantSlopes,Measure.map_apply slope_joint_measurable hs,
    Measure.restrict_apply (slope_joint_measurable hs)]

theorem distant_split (hB : ∀ p ∈ K, |p.re| ≤ B) (ha : 0 < a)
    (hc : c ≤ 1) (hc' : 2*B*c ≤ a) (hd : 0 < D)
    (he : |v-e| ≤ D) :
    (fun w : ℂ × ℂ => slope w.1 w.2) ⁻¹' closedBall v (c*D) ∩ distantPairs K a ⊆
      matchedPairs K a e v D ∪ extraPairs K a e v D := by
  rintro ⟨p,q⟩ ⟨hw,hp,hq,hx⟩
  change slope p q ∈ closedBall v (c*D) at hw
  rw [mem_closedBall,Real.dist_eq] at hw
  have hv := hw.trans (mul_le_of_le_one_left hd.le hc)
  have hne := sub_ne_zero.mp (abs_pos.mp (ha.trans_le hx))
  have hm : p ∈ partnerRegion K a e (2*D) := by
    refine ⟨hp,q,hq,hx,?_⟩
    rw [height_slope hne]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith [abs_sub_le (slope p q) v e]
  by_cases h : p ∈ partnerRegion K a e 0
  · apply Or.inl
    refine ⟨h,?_⟩
    change |lineHeight v p-lineHeight v q| ≤ a*D
    rw [abs_sub_comm,height_slope hne]
    have hu : |q.re-p.re| ≤ 2*B := by linarith [abs_sub q.re p.re,hB q hq,hB p hp]
    have hz := mul_le_mul hw hu (abs_nonneg _) ((abs_nonneg _).trans hw)
    linarith [mul_le_mul_of_nonneg_right hc' hd.le]
  exact Or.inr ⟨⟨hm,h⟩,show slope p q ∈ closedBall v D by rwa [mem_closedBall,Real.dist_eq]⟩

end BandGap

end Directions
