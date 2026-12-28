module

public import Directions.Reduction.JamisonSlice

/-!
# Monotone parametrization of a bounded atomless half-measure, with exact strict tails
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

variable {μ : Measure ℝ} {a b t : ℝ} {f : ℝ → ℝ}

/-- The distribution function scaled for a measure of mass one half. -/
def rank (μ : Measure ℝ) (x : ℝ) : ℝ := 2 * μ.real (Iic x)

theorem rank_mono (μ : Measure ℝ) [IsFiniteMeasure μ] : Monotone (rank μ) := by
  intro x y h
  exact mul_le_mul_of_nonneg_left (measureReal_mono (Iic_subset_Iic.mpr h)) (by norm_num)

theorem rank_mem [IsFiniteMeasure μ] (hm : mass μ = 1 / 2) (x : ℝ) :
    rank μ x ∈ Icc (0 : ℝ) 1 := by
  have h := measureReal_mono (μ := μ) (subset_univ (Iic x))
  unfold rank
  unfold mass at hm
  exact ⟨mul_nonneg (by norm_num) measureReal_nonneg, by linarith⟩

theorem quantile_exists [IsFiniteMeasure μ] [NullSingletonClass μ]
    (hm : mass μ = 1 / 2) (h : ∀ᵐ x ∂μ, a < x ∧ x ≤ b) :
    ∃ f : ℝ → ℝ, Monotone f ∧ StrictMonoOn f (Icc 0 1) ∧
      (∀ t, f t ∈ Icc a b) ∧ ∀ t ∈ Icc (0 : ℝ) 1, rank μ (f t) = t := by
  have : (ae μ).NeBot := ae_neBot.mpr (by
    intro he
    rw [he, mass, measureReal_zero] at hm
    norm_num at hm)
  obtain ⟨x, hx, hx'⟩ := h.exists
  have hab := hx.le.trans hx'
  have hp : ∀ y ∈ Icc a b, rank μ y = 2 * ∫ _ : ℝ in a..y, (1 : ℝ) ∂μ := by
    intro y hy
    rw [intervalIntegral.integral_of_le hy.1, setIntegral_const, smul_eq_mul, mul_one]
    unfold rank
    congr 1
    apply measureReal_congr
    filter_upwards [h] with z hz
    exact (and_iff_right hz.1).symm
  have hc : ContinuousOn (rank μ) (Icc a b) :=
    ((continuous_const (y := (2 : ℝ))).mul ((integrable_const (μ := μ) (1 : ℝ)).continuous_primitive a)).continuousOn.congr hp
  have ha : rank μ a = 0 := by
    rw [hp _ (left_mem_Icc.mpr hab), intervalIntegral.integral_same, mul_zero]
  have hb : rank μ b = 1 := by
    have h' : μ.real (Iic b) = μ.real univ := by
      apply measureReal_congr
      filter_upwards [h] with z hz
      exact iff_true_intro hz.2
    unfold rank
    rw [h', show μ.real univ = 1 / 2 from hm]
    norm_num
  have hall : ∀ t : Icc (0 : ℝ) 1, ∃ y ∈ Icc a b, rank μ y = t := by
    intro t
    exact intermediate_value_Icc hab hc (by rw [ha, hb]; exact t.2)
  choose q hq hr using hall
  have hq' : StrictMono q := by
    intro u v huv
    by_contra! he
    have he' := rank_mono μ he
    rw [hr, hr] at he'
    exact (not_le.mpr huv) he'
  let f := q ∘ projIcc (0 : ℝ) 1 zero_le_one
  have hf : ∀ t ∈ Icc (0 : ℝ) 1, rank μ (f t) = t := by
    intro t ht
    simp only [f, Function.comp_apply, projIcc_of_mem zero_le_one ht, hr]
  refine ⟨f, hq'.monotone.comp (monotone_projIcc _), ?_, fun _ => hq _, hf⟩
  intro u hu v hv huv
  by_contra! he
  have he' := rank_mono μ he
  rw [hf _ hv, hf _ hu] at he'
  exact (not_le.mpr huv) he'

/-- Matching the rank almost inverts a possibly flat distribution function.
The measure sandwich loses only the single boundary rank. -/
theorem quantile_law [IsFiniteMeasure μ]
    (hm : mass μ = 1 / 2) (hf : Monotone f)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, rank μ (f t) = t) :
    upper f 0 = μ := by
  apply Measure.ext_of_Iic
  intro x
  have hr := rank_mem hm x
  have hi : Ioo (0 : ℝ) (rank μ x) ⊆ f ⁻¹' Iic x ∩ Ioc 0 1 := by
    intro t ht
    have ht' := ht.2.le.trans hr.2
    refine ⟨?_, ht.1, ht'⟩
    change f t ≤ x
    by_contra! h
    have h' := rank_mono μ h.le
    rw [hq _ ⟨ht.1.le, ht'⟩] at h'
    exact (not_le.mpr ht.2) h'
  have ho : f ⁻¹' Iic x ∩ Ioc (0 : ℝ) 1 ⊆ Ioc 0 (rank μ x) := by
    rintro t ⟨ht, hl, hu⟩
    exact ⟨hl, (hq _ ⟨hl.le, hu⟩).symm.trans_le (rank_mono μ ht)⟩
  have hl := measureReal_mono (μ := volume) hi (ne_top_of_le_ne_top (by finiteness) (measure_mono ho))
  have hu := measureReal_mono (μ := volume) ho
  rw [Real.volume_real_Ioo, sub_zero, max_eq_left hr.1] at hl
  rw [Real.volume_real_Ioc, sub_zero, max_eq_left hr.1] at hu
  have hv := le_antisymm hu hl
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  change (upper f 0).real (Iic x) = μ.real (Iic x)
  unfold upper portion
  rw [measureReal_nnreal_smul_apply]
  have he : ((volume.restrict (Ioc (0 : ℝ) 1)).map f).real (Iic x) =
      volume.real (f ⁻¹' Iic x ∩ Ioc 0 1) := by
    unfold Measure.real
    rw [Measure.map_apply hf.measurable measurableSet_Iic,
      Measure.restrict_apply (hf.measurable measurableSet_Iic)]
  rw [he, hv, rank]
  norm_num
  ring

theorem quantile_tail (hf : Monotone f) (hs : StrictMonoOn f (Icc 0 1))
    (ht : t ∈ Icc (0 : ℝ) 1) : (upper f 0).restrict (Ioi (f t)) = upper f t := by
  have hi : f ⁻¹' Ioi (f t) ∩ Ioc (0 : ℝ) 1 = Ioc t 1 := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioc]
    constructor
    · rintro ⟨h, hl, hu⟩
      exact ⟨(hs.lt_iff_lt ht ⟨hl.le, hu⟩).mp h, hu⟩
    · rintro ⟨h, hu⟩
      have hl := ht.1.trans_lt h
      exact ⟨hs ht ⟨hl.le, hu⟩ h, hl, hu⟩
  unfold upper portion
  rw [Measure.restrict_smul, Measure.restrict_map hf.measurable measurableSet_Ioi,
    Measure.restrict_restrict (hf.measurable measurableSet_Ioi), hi]

/-- Upper-tail realization for every rank, including both endpoints. -/
theorem upper_quantile [IsFiniteMeasure μ] [NullSingletonClass μ]
    (hm : mass μ = 1 / 2) (h : ∀ᵐ x ∂μ, a < x ∧ x ≤ b) :
    ∃ f : ℝ → ℝ, Monotone f ∧ (∀ t, f t ∈ Icc a b) ∧ upper f 0 = μ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, μ.restrict (Ioi (f t)) = upper f t := by
  obtain ⟨f, hf, hs, hi, hq⟩ := quantile_exists hm h
  have he := quantile_law hm hf hq
  exact ⟨f, hf, hi, he, fun t ht => he ▸ quantile_tail hf hs ht⟩

theorem atomless_map [NullSingletonClass μ] (hf : Measurable f)
    (hi : Function.Injective f) : NullSingletonClass (μ.map f) := by
  constructor
  intro x
  rw [Measure.map_apply hf (measurableSet_singleton _)]
  exact (subsingleton_singleton.preimage hi).measure_zero _

theorem mass_map (μ : Measure ℝ) (hf : Measurable f) : mass (μ.map f) = mass μ := by
  simp only [mass, Measure.real, Measure.map_apply hf MeasurableSet.univ, preimage_univ]

theorem reflect_twice (μ : Measure ℝ) : (μ.map Neg.neg).map Neg.neg = μ := by
  rw [Measure.map_map measurable_neg measurable_neg]
  simpa only [Function.comp_def, neg_neg] using Measure.map_id' (μ := μ)

theorem reflect_upper (hf : Monotone f) (t : ℝ) : (upper f t).map Neg.neg = lower f t := by
  unfold upper lower portion
  rw [Measure.map_smul _ measurable_neg.aemeasurable, Measure.map_map measurable_neg hf.measurable]
  rfl

/-- Lower-tail realization by reflection. -/
theorem lower_quantile [IsFiniteMeasure μ] [NullSingletonClass μ]
    (hm : mass μ = 1 / 2) (h : ∀ᵐ x ∂μ, x < a ∧ -x ≤ b) :
    ∃ g : ℝ → ℝ, Monotone g ∧ (∀ t, g t ∈ Icc (-a) b) ∧ lower g 0 = μ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, μ.restrict (Iio (-g t)) = lower g t := by
  have : NullSingletonClass (μ.map Neg.neg) := atomless_map measurable_neg neg_injective
  have hm' : mass (μ.map Neg.neg) = 1 / 2 := (mass_map μ measurable_neg).trans hm
  have h' : ∀ᵐ x ∂μ.map Neg.neg, -a < x ∧ x ≤ b := by
    rw [ae_map_iff measurable_neg.aemeasurable
      (show MeasurableSet {x : ℝ | -a < x ∧ x ≤ b} from measurableSet_Ioc)]
    exact h.mono fun _ hx => ⟨neg_lt_neg hx.1, hx.2⟩
  obtain ⟨g, hg, hi, he, ht⟩ := upper_quantile hm' h'
  refine ⟨g, hg, hi, ?_, ?_⟩
  · rw [← reflect_upper hg, he, reflect_twice]
  intro t ht'
  have hpre : Neg.neg ⁻¹' Ioi (g t) = Iio (-g t) := by
    ext x
    change g t < -x ↔ x < -g t
    constructor <;> intro h0 <;> linarith only [h0]
  rw [← reflect_upper hg, ← ht _ ht', Measure.restrict_map measurable_neg measurableSet_Ioi,
    hpre, reflect_twice]

end Trace
end Directions
