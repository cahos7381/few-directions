module

public import Directions.Rigidity.BandGapLengthCover

/-!
# Uniform small-ball control bounds the scaled restricted measure by diameter
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ξ : Measure ℂ} {S T : Set ℂ} {p : ℂ} {C u r : ℝ}


theorem small_linear_diameter [IsFiniteMeasure μ] (hC : 0 < C) (hu : 0 < u)
    (hS : ediam S ≤ ENNReal.ofReal u) :
    (ENNReal.ofReal C • μ.restrict (smallLinear μ C u)) S ≤ ediam S := by
  let G := smallLinear μ C u
  have ht : ediam S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS
  refine (measure_mono (subset_closure (s := S))).trans ?_
  rw [smul_apply,smul_eq_mul,Measure.restrict_apply isClosed_closure.measurableSet]
  by_cases he : (closure S ∩ G).Nonempty
  · obtain ⟨p,hp,hg⟩ := he
    have hx : closure S ∩ G ⊆ closedBall p (ediam S).toReal := by
      intro x h
      rw [mem_closedBall,dist_edist]
      apply ENNReal.toReal_mono ht
      simpa only [ediam_closure] using edist_le_ediam_of_mem h.1 hp
    have hb := mul_le_mul_of_nonneg_left (measureReal_mono (μ:=μ) hx) hC.le
    have hr : (ediam S).toReal ≤ u := by
      simpa only [ENNReal.toReal_ofReal hu.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
    rw [← ENNReal.toReal_le_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) ht,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal hC.le]
    exact hb.trans (hg _ ENNReal.toReal_nonneg hr)
  · change ENNReal.ofReal C * μ (closure S ∩ G) ≤ ediam S
    rw [Set.not_nonempty_iff_eq_empty.mp he,measure_empty,mul_zero]
    exact bot_le

end BandGap

end Directions
