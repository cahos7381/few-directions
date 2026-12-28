module

public import Directions.Reduction.Mantle27Angular
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Differentiation data for the angular interval kernel
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


open Metric

def boxMean (μ : Measure ℝ) (s r : ℝ) := μ.real (closedBall s r) / (2*r)

structure BoxData (μ : Measure ℝ) (s L : ℝ) : Prop where
  bound : ∃ C : ℝ, ∀ r : ℝ, 0 < r → boxMean μ s r ≤ C
  limit : Tendsto (boxMean μ s) (𝓝[>] 0) (𝓝 L)

variable {μ : Measure ℝ} {s r L : ℝ}

theorem boxMean_measurable (μ : Measure ℝ) (s : ℝ) : Measurable (boxMean μ s) := by
  have hm : Monotone (fun r => μ (closedBall s r)) :=
    fun _ _ h => measure_mono (closedBall_subset_closedBall h)
  exact hm.measurable.ennreal_toReal.div (measurable_const.mul measurable_id)

theorem boxMean_nonneg (μ : Measure ℝ) (s : ℝ) (hr : 0 < r) : 0 ≤ boxMean μ s r :=
  div_nonneg measureReal_nonneg (by positivity)

theorem boxMean_integral [IsLocallyFiniteMeasure μ] (s r : ℝ) :
    (∫ d, boxKernel r (s-d) ∂μ) = boxMean μ s r := by
  have hi : (fun d => boxKernel r (s-d)) = (closedBall s r).indicator (fun _ => (2*r)⁻¹) := by
    ext d
    simp [boxKernel,indicator,mem_closedBall,Real.dist_eq,abs_sub_comm s d]
  rw [hi,integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,boxMean,div_eq_mul_inv]

theorem boxMean_integrable [IsLocallyFiniteMeasure μ] (s r : ℝ) :
    Integrable (fun d => boxKernel r (s-d)) μ := by
  have hi : (fun d => boxKernel r (s-d)) = (closedBall s r).indicator (fun _ => (2*r)⁻¹) := by
    ext d
    simp [boxKernel,indicator,mem_closedBall,Real.dist_eq,abs_sub_comm s d]
  rw [hi,integrable_indicator_iff measurableSet_closedBall]
  exact integrableOn_const measure_closedBall_lt_top.ne

theorem BoxData.volume (s : ℝ) : BoxData MeasureTheory.volume s 1 := by
  have h (r : ℝ) (hr : 0 < r) : boxMean MeasureTheory.volume s r = 1 := by
    rw [boxMean,Real.volume_real_closedBall hr.le,div_self (by positivity)]
  exact ⟨⟨1,fun r hr => (h r hr).le⟩,tendsto_const_nhds.congr'
    (eventually_mem_nhdsWithin.mono (fun _ hr => (h _ hr).symm))⟩

theorem BoxData.of_limit [IsFiniteMeasure μ] (h : Tendsto (boxMean μ s) (𝓝[>] 0) (𝓝 L)) :
    BoxData μ s L := by
  obtain ⟨δ,hδ,hnear⟩ := Metric.mem_nhdsWithin_iff.mp
    (h.eventually (gt_mem_nhds (lt_add_one L)))
  refine ⟨⟨max (L+1) (μ.real univ / (2*δ)),?_⟩,h⟩
  intro r hr
  rcases lt_or_ge r δ with he|he
  · have hh : r ∈ ball 0 δ := by simpa [Real.dist_eq,abs_of_pos hr]
    exact le_max_of_le_left (le_of_lt (hnear ⟨hh,hr⟩))
  exact le_max_of_le_right (div_le_div₀ measureReal_nonneg
    (measureReal_mono (μ := μ) (subset_univ _)) (by positivity) (by gcongr))

theorem BoxData.no_atom [IsLocallyFiniteMeasure μ] (h : BoxData μ s L) :
    ∀ᵐ d ∂μ, s-d ≠ 0 := by
  have hu : Tendsto (fun r => boxMean μ s r * (2*r)) (𝓝[>] 0) (𝓝 0) := by
    simpa using h.limit.mul (tendsto_nhdsWithin_of_tendsto_nhds
      (show Continuous (fun r : ℝ => 2*r) from by fun_prop).continuousAt)
  have hv : μ.real {s} ≤ 0 := by
    apply ge_of_tendsto hu
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    rw [boxMean,div_mul_cancel₀ _ (by positivity)]
    exact measureReal_mono (singleton_subset_iff.mpr (mem_closedBall_self hr.le)) measure_closedBall_lt_top.ne
  have hz := (measureReal_eq_zero_iff isCompact_singleton.measure_lt_top.ne).mp (le_antisymm hv measureReal_nonneg)
  rw [ae_iff]
  simpa [sub_eq_zero,eq_comm] using hz

theorem boxData_ae (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ s : ℝ, BoxData μ s ((μ.rnDeriv volume s).toReal) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ volume,μ.rnDeriv_lt_top volume]
    with s hs hn
  apply BoxData.of_limit
  apply ((ENNReal.tendsto_toReal hn.ne).comp hs).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  simp only [Function.comp_apply,ENNReal.toReal_div,boxMean,measureReal_def]
  rw [Real.volume_closedBall,ENNReal.toReal_ofReal (by positivity)]

end Directions.Mantle
