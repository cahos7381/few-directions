module

public import Directions.Rigidity.Mantle27RayTrace

/-!
# Real limits of the maximal energy from two one-sided estimates
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Metric Real
open scoped ComplexConjugate
variable {W V U : Set ℝ} {H : ℝ → ℝ → ℝ} {G : ℂ → ℝ}
  {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {C T x h t : ℝ}

/-- H is the maximal energy with the direction terms removed. The first bound
is the pointwise loss from the external field. The second comes from testing
the real optimizer and domination by the observer's slope measure ν. -/
structure HeightBounds (H : ℝ → ℝ → ℝ) (ν : Measure ℝ) (W : Set ℝ) (C T : ℝ) : Prop where
  positive : 0 < T
  real : Measurable (fun x => H x 0)
  upper_half : ∀ h ∈ Ioo (0:ℝ) T, Measurable (fun x => H x h) ∧
    IntegrableOn (fun x => H x h) W
  continuous : ∀ x ∈ W, ContinuousOn (H x) (Ioo (0:ℝ) T)
  bounds : ∃ e : ℝ → ℝ, Tendsto e (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ e t ∧ ∀ x ∈ W, ∀ h ∈ Ioc (0:ℝ) t,
      H x h ≤ H x 0 + h*e t ∧
      H x 0 ≤ H x h + h*(C*slopeMean ν x h+e t)

omit [IsFiniteMeasure ν] in
theorem HeightBounds.trace (hb : HeightBounds H ν W C T)
    (hν : Tendsto (slopeMean ν x) (𝓝[>] 0) (𝓝 h)) (hx : x ∈ W) :
    Tendsto (H x) (𝓝[>] 0) (𝓝 (H x 0)) := by
  obtain ⟨e,he,ha⟩ := hb.bounds
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)
  have hl := (tendsto_const_nhds (x := H x 0)).sub
    (ht.mul ((hν.const_mul C).add he))
  have hu := (tendsto_const_nhds (x := H x 0)).add (ht.mul he)
  rw [zero_mul,sub_zero] at hl
  rw [zero_mul,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [ha,self_mem_nhdsWithin] with r hr hr'
    exact sub_le_iff_le_add.mpr (hr.2 x hx r ⟨hr',le_rfl⟩).2
  filter_upwards [ha,self_mem_nhdsWithin] with r hr hr'
  exact (hr.2 x hx r ⟨hr',le_rfl⟩).1

theorem HeightBounds.real_int (hb : HeightBounds H ν W C T)
    (hw : MeasurableSet W) (hW : volume W ≠ ⊤) :
    IntegrableOn (fun x => H x 0) W := by
  have : IsFiniteMeasure (volume.restrict W) := ⟨by rwa [Measure.restrict_apply_univ,
    lt_top_iff_ne_top]⟩
  obtain ⟨e,_,ha⟩ := hb.bounds
  obtain ⟨r,hr,hr₀,hrt⟩ := (ha.and
    (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hb.positive)))).exists
  have hpos : 0 < r := hr₀
  have hi := (hb.upper_half r ⟨hpos,hrt⟩).2
  have hj := ((slopeMean_integrable ν hpos).const_mul C).integrableOn (s := W)
  have hm := (hi.abs.fun_add ((hj.abs.fun_add (integrable_const (e r))).const_mul r))
  apply hm.mono' hb.real.aestronglyMeasurable
  filter_upwards [ae_restrict_mem hw] with x hx
  have hh := hr.2 x hx r ⟨hpos,le_rfl⟩
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · linarith only [hh.1,neg_le_abs (H x r),
      mul_nonneg hpos.le (abs_nonneg (C*slopeMean ν x r))]
  linarith only [hh.2,le_abs_self (H x r),mul_le_mul_of_nonneg_left
    (le_abs_self (C*slopeMean ν x r)) hpos.le]

end Directions.Mantle
