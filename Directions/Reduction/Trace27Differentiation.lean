module

public import Directions.Reduction.Trace27Atlas
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Symmetric and one-sided first-order masses on the real line
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter Metric
open scoped Topology

variable {η : Measure ℝ} {s h a L : ℝ} {D : Set ℝ}

def lineDensity (η : Measure ℝ) (s : ℝ) := (η.rnDeriv volume s).toReal

def ballRate (η : Measure ℝ) (s h : ℝ) := η.real (closedBall s h)/(2*h)

def segmentRate (η : Measure ℝ) (s h : ℝ) := η.real (segmentOf s h)/|h|

theorem ballRate_ae (η : Measure ℝ) [IsLocallyFiniteMeasure η] :
    ∀ᵐ s : ℝ, Tendsto (ballRate η s) (𝓝[>] 0) (𝓝 (lineDensity η s)) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv η volume,η.rnDeriv_lt_top volume]
    with s hs hn
  apply ((ENNReal.tendsto_toReal hn.ne).comp hs).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  simp only [Function.comp_apply,ENNReal.toReal_div,ballRate,measureReal_def]
  rw [Real.volume_closedBall,ENNReal.toReal_ofReal (by positivity)]

theorem ballRate_complement (hd : MeasurableSet D) :
    ∀ᵐ s : ℝ, s ∈ D → Tendsto (ballRate (volume.restrict Dᶜ) s) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [ballRate_ae (volume.restrict Dᶜ),Measure.rnDeriv_restrict_self volume hd.compl]
    with s hs he
  intro hx
  rw [lineDensity,he,indicator_of_notMem (show s ∉ Dᶜ from fun h => h hx),ENNReal.toReal_zero] at hs
  exact hs

theorem segment_volume (s h : ℝ) : volume.real (segmentOf s h) = |h| := by
  rw [segmentOf, Real.volume_real_Ioc]
  rcases le_total 0 h with hp|hp
  · have he : s ≤ s+h := by linarith
    rw [min_eq_left he,max_eq_right he,max_eq_left (by linarith),abs_of_nonneg hp]
    ring
  · have he : s+h ≤ s := by linarith
    rw [min_eq_right he,max_eq_left he,max_eq_left (by linarith),abs_of_nonpos hp]
    ring

theorem segment_in_ball (s h : ℝ) : segmentOf s h ⊆ closedBall s |h| := by
  rw [Real.closedBall_eq_Icc,segmentOf]
  exact Ioc_subset_Icc_self.trans (Icc_subset_Icc
    (le_min (by linarith [abs_nonneg h]) (by linarith [neg_le_abs h]))
    (max_le (by linarith [abs_nonneg h]) (by linarith [le_abs_self h])))

theorem segment_disjoint (s h : ℝ) : Disjoint (segmentOf s h) (segmentOf s (-h)) := by
  unfold segmentOf
  rcases le_total 0 h with hp|hp
  · apply Disjoint.symm
    apply Ioc_disjoint_Ioc_of_le
    exact max_le (le_min le_rfl (by linarith)) (le_min (by linarith) (by linarith))
  · apply Ioc_disjoint_Ioc_of_le
    exact max_le (le_min le_rfl (by linarith)) (le_min (by linarith) (by linarith))

theorem segment_double [IsFiniteMeasure η] (s h : ℝ) :
    segmentRate η s h + segmentRate η s (-h) ≤ 2 * ballRate η s |h| := by
  have hu : segmentOf s h ∪ segmentOf s (-h) ⊆ closedBall s |h| :=
    union_subset (segment_in_ball _ _) (by simpa only [abs_neg] using segment_in_ball s (-h))
  rw [segmentRate,segmentRate,abs_neg,← add_div,
    ← measureReal_union (segment_disjoint s h) measurableSet_Ioc,ballRate]
  apply (div_le_div_of_nonneg_right (measureReal_mono hu) (abs_nonneg _)).trans_eq
  field_simp

end Trace
end Directions
