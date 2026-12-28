module

public import Directions.Rigidity.BandGapUpperCover

/-!
# A diameter estimate for upper-density sets at each covering scale
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {z w h a b : ℂ} {r s R A B C D δ ε : ℝ}


variable {S T : Set ℂ} {n : ℕ}


theorem heavy_diameter [IsFiniteMeasure μ] (hA : 0 ≤ A)
    (h : r ≤ A * μ.real (closedBall z r)) :
    ediam (closedBall z r) ≤ 2 * ENNReal.ofReal A * μ (closedBall z r) := by
  apply ediam_closedBall_le.trans
  rw [mul_assoc]
  apply mul_le_mul_right
  have h' := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_mul hA,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h'

theorem heavy_content (μ : Measure ℂ) [IsFiniteMeasure μ] (hA : 0 ≤ A)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    μH[1] (heavySites μ A) ≤ 2 * ENNReal.ofReal A * (μ (heavySites μ A) + δ) := by
  let R := fun n : ℕ => 1 / ((n:ℝ) + 1)
  have hr (n : ℕ) : 0 < R n := by unfold R; positivity
  choose t r ht hb hc hs using fun n : ℕ => heavy_cover μ A (hr n) hδ
  have hc' (n : ℕ) : Countable (t n) := Set.countable_coe_iff.mpr (ht n)
  let U := fun (n : ℕ) (x : t n) => closedBall x.val (r n x.val)
  have h₀ : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h₁ := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h₀)
    (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
  rw [ENNReal.ofReal_zero,mul_zero] at h₁
  refine (Measure.hausdorffMeasure_le_liminf_tsum 1 _ _ h₁ U
    (Eventually.of_forall fun n x => ?_) (Eventually.of_forall hc)).trans ?_
  · exact ediam_closedBall_le.trans (mul_le_mul_right
      (ENNReal.ofReal_le_ofReal (hb n x x.property).2.1.le) _)
  · refine liminf_le_of_frequently_le ?_
    apply Eventually.frequently
    filter_upwards with n
    refine le_trans ?_ (mul_le_mul_right (hs n) _)
    rw [← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro x
    simp only [ENNReal.rpow_one]
    exact heavy_diameter hA (hb n x x.property).2.2

end BandGap

end Directions
