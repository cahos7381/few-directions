module

public import Directions.Reduction.Trace27Differentiation

/-!
# A true CDF derivative from centered differentiation and threshold sets
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter Metric
open scoped Topology

variable {η : Measure ℝ} {s h a L : ℝ} {D X : Set ℝ}

def denAbove (η : Measure ℝ) (a : ℝ) := {s | a < lineDensity η s}

theorem denAbove_measurable (η : Measure ℝ) (a : ℝ) : MeasurableSet (denAbove η a) :=
  measurableSet_lt measurable_const (η.measurable_rnDeriv volume).ennreal_toReal

theorem denAbove_mass [IsFiniteMeasure η] (ha : 0 ≤ a) (hx : MeasurableSet X) :
    a * volume.real (X ∩ denAbove η a) ≤ η.real X := by
  let D := denAbove η a
  have hm : MeasurableSet (X ∩ D) := hx.inter (denAbove_measurable _ _)
  have hl : ENNReal.ofReal a * volume (X ∩ D) ≤ η X := by
    apply le_trans _ (measure_mono (show X ∩ D ⊆ X from inter_subset_left))
    apply le_trans _ (η.withDensity_rnDeriv_le volume _)
    rw [withDensity_apply _ hm,← setLIntegral_const]
    apply setLIntegral_mono' hm
    intro u hu
    exact (ENNReal.ofReal_le_ofReal (le_of_lt hu.2)).trans ENNReal.ofReal_toReal_le
  have ht := ENNReal.toReal_mono (measure_lt_top η _).ne hl
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal ha] at ht
  exact ht

theorem segment_loss (hd : MeasurableSet D) (s h : ℝ) :
    |h| - volume.real (segmentOf s h ∩ D) ≤ (volume.restrict Dᶜ).real (closedBall s |h|) := by
  have him : MeasurableSet (segmentOf s h) := measurableSet_Ioc
  have hi : segmentOf s h \ (segmentOf s h ∩ D) ⊆ closedBall s |h| ∩ Dᶜ :=
    fun _ hx => ⟨segment_in_ball _ _ hx.1,fun h' => hx.2 ⟨hx.1,h'⟩⟩
  have hm := measureReal_mono (μ := volume) hi
    (measure_ne_top_of_subset inter_subset_left measure_closedBall_lt_top.ne)
  rw [measureReal_sdiff inter_subset_left (him.inter hd)
    (measure_ne_top_of_subset (segment_in_ball _ _) measure_closedBall_lt_top.ne),
    segment_volume,← measureReal_restrict_apply measurableSet_closedBall] at hm
  exact hm

theorem segment_lower [IsFiniteMeasure η] (ha : 0 ≤ a) (s : ℝ) (hh : h ≠ 0) :
    a * (1 - 2 * ballRate (volume.restrict (denAbove η a)ᶜ) s |h|) ≤ segmentRate η s h := by
  let D := denAbove η a
  have ht := segment_loss (denAbove_measurable η a) s h
  have hn := denAbove_mass (η := η) ha (X := segmentOf s h) measurableSet_Ioc
  have hp := abs_pos.mpr hh
  rw [segmentRate,le_div_iff₀ hp,ballRate]
  rw [mul_assoc,sub_mul,one_mul]
  have he (m : ℝ) : 2*(m/(2*|h|))*|h| = m := by field_simp
  rw [he]
  exact (mul_le_mul_of_nonneg_left (sub_le_comm.mp ht) ha).trans hn

theorem segment_both_lower [IsFiniteMeasure η] (ha : 0 ≤ a) (s : ℝ) (hh : h ≠ 0) :
    a * (1 - 2 * ballRate (volume.restrict (denAbove η a)ᶜ) s |h|) ≤
      min (segmentRate η s h) (segmentRate η s (-h)) := by
  apply le_min (segment_lower ha s hh)
  simpa only [abs_neg] using segment_lower (η := η) ha s (neg_ne_zero.mpr hh)

theorem segment_lower_ae (η : Measure ℝ) [IsFiniteMeasure η] :
    ∀ᵐ s : ℝ, ∀ c : ℝ, c < lineDensity η s →
      ∀ᶠ h : ℝ in 𝓝[≠] 0, c < min (segmentRate η s h) (segmentRate η s (-h)) := by
  have hu := ae_all_iff.mpr (fun q : ℚ => ballRate_complement (denAbove_measurable η q))
  filter_upwards [hu] with s hs
  intro c hc
  rcases lt_or_ge c 0 with hn|hn
  · exact Eventually.of_forall fun _ => lt_min
      (hn.trans_le (div_nonneg measureReal_nonneg (abs_nonneg _)))
      (hn.trans_le (div_nonneg measureReal_nonneg (abs_nonneg _)))
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hc
  have ht := ((hs q hq').comp tendsto_abs_nhdsNE_zero)
  have hv := ((ht.const_mul (2:ℝ)).const_sub (1:ℝ)).const_mul (q:ℝ)
  rw [mul_zero,sub_zero,mul_one] at hv
  filter_upwards [hv.eventually (eventually_gt_nhds hq),eventually_mem_nhdsWithin]
    with h he hh
  exact he.trans_le (segment_both_lower (hn.trans hq.le) s hh)

end Trace
end Directions
