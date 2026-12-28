module

public import Directions.Reduction.Trace27Threshold

/-!
# True derivative data and label selection hold Lebesgue almost everywhere
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {η Λ : Measure ℝ} {G : Set ℝ} {L : ℝ → ℝ}

theorem lineDensity_measurable (η : Measure ℝ) : Measurable (lineDensity η) :=
  (η.measurable_rnDeriv volume).ennreal_toReal

theorem lineDensity_ae (η : Measure ℝ) [IsFiniteMeasure η] :
    ∀ᵐ s : ℝ, DensityAt η s (lineDensity η s) := by
  filter_upwards [ballRate_ae η,segment_lower_ae η] with s hb hl
  rw [DensityAt,hasDerivAt_iff_tendsto_slope_zero]
  simp only [secant_real]
  change Tendsto (segmentRate η s) (𝓝[≠] 0) (𝓝 (lineDensity η s))
  rw [tendsto_order]
  constructor
  · intro c hc
    filter_upwards [hl c hc] with h hh
    exact (lt_min_iff.mp hh).1
  · intro c hc
    let e := (c-lineDensity η s)/4
    have he : 0 < e := by unfold e; linarith
    have ht := (hb.comp tendsto_abs_nhdsNE_zero).eventually
      (eventually_lt_nhds (lt_add_of_pos_right _ he))
    filter_upwards [hl _ (sub_lt_self _ he),ht] with h hh ht'
    have hd := segment_double (η := η) s h
    have hn := (lt_min_iff.mp hh).2
    simp only [Function.comp_apply] at ht'
    unfold e at ht' hn
    linarith

theorem lineDensity_restrict_zero [IsFiniteMeasure η] {D : Set ℝ} (hd : MeasurableSet D) :
    ∀ᵐ s : ℝ, s ∈ D → DensityAt (η.restrict Dᶜ) s 0 := by
  filter_upwards [lineDensity_ae (η.restrict Dᶜ),η.rnDeriv_restrict volume hd.compl]
    with s hs he
  intro hx
  rw [lineDensity,he,indicator_of_notMem (show s ∉ Dᶜ from fun h => h hx),
    ENNReal.toReal_zero] at hs
  exact hs

theorem Chord.labelPoint_ae (Λ : Measure ℝ) [IsFiniteMeasure Λ]
    (hg : MeasurableSet G) (hl : Measurable L) :
    ∀ᵐ s : ℝ, s ∈ G → LabelPoint Λ G L s (L s) := by
  have ha := ae_all_iff.mpr fun q : ℚ => ae_all_iff.mpr fun r : ℚ =>
    lineDensity_restrict_zero (η := Λ) (hg.inter (hl
      (measurableSet_Ioo (a := (q:ℝ)) (b := (r:ℝ)))))
  filter_upwards [ha] with s hs
  intro hx ε he
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (sub_lt_self (L s) he)
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (lt_add_of_pos_right (L s) he)
  refine ⟨G ∩ L ⁻¹' Ioo (q:ℝ) r,hg.inter (hl measurableSet_Ioo),inter_subset_left,?_,
    hs q r ⟨hx,hq',hr⟩⟩
  intro u hu
  have hi : (q:ℝ) < L u ∧ L u < r := hu.2
  rw [abs_le]
  constructor <;> linarith only [hi.1,hi.2,hq,hr']

end Trace
end Directions
