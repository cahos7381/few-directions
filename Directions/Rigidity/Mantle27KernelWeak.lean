module

public import Directions.Rigidity.Mantle27KernelTest

/-!
# Weak convergence of the vertical logarithmic increments as measures
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


variable {h a C : ℝ} {φ : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem slopeMean_measurable (μ : Measure ℝ) [SFinite μ] (h : ℝ) :
    Measurable (slopeMean μ h ·) := by
  have hm : Measurable (Function.uncurry (fun b d : ℝ => slopeKernel b (h-d))) := by
    unfold Function.uncurry slopeKernel
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem slope_bivariate_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (hh : 0 < h) :
    Integrable (fun p : ℝ × ℝ => slopeKernel h (p.1-p.2)) (volume.prod μ) := by
  have hm : Measurable (fun p : ℝ × ℝ => slopeKernel h (p.1-p.2)) :=
    (slopeKernel_measurable h).comp (measurable_fst.sub measurable_snd)
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ (slopeKernel_shift hh),?_⟩
  have he (d : ℝ) : (∫ s, ‖slopeKernel h (s-d)‖) = 1 := by
    simp only [Real.norm_eq_abs,abs_of_nonneg (slopeKernel_nonneg hh _)]
    rw [integral_sub_right_eq_self (slopeKernel h),slopeKernel_mass hh]
  simp only [he]
  exact integrable_const _

theorem slopeMean_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (hh : 0 < h) :
    Integrable (fun s => slopeMean μ s h) :=
  (slope_bivariate_integrable μ hh).integral_prod_left

theorem kernelTest_measurable (hφ : Measurable φ) (a h : ℝ) :
    Measurable (kernelTest φ a h) := by
  have hm : Measurable (Function.uncurry (fun d s : ℝ => φ (s-a) * slopeKernel h (s-d))) := by
    unfold Function.uncurry slopeKernel
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem slopeMean_test (μ : Measure ℝ) [IsFiniteMeasure μ] (hφ : Measurable φ)
    (hb : ∀ x, ‖φ x‖ ≤ C) (a : ℝ) (hh : 0 < h) :
    (∫ s, φ (s-a)*slopeMean μ s h) = ∫ d, kernelTest φ a h d ∂μ := by
  have hi : Integrable
      (Function.uncurry (fun s d => φ (s-a) * slopeKernel h (s-d))) (volume.prod μ) :=
    (slope_bivariate_integrable μ hh).bdd_mul
      (hφ.comp (measurable_fst.sub measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun _ => hb _)
  unfold slopeMean kernelTest
  simp_rw [← integral_const_mul]
  exact integral_integral_swap hi

theorem slopeMean_test_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {H A : ι → ℝ} (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hH : Tendsto H l (𝓝[>] 0)) (hA : Tendsto A l (𝓝 0))
    (hc : Continuous φ) (hb : ∀ x, ‖φ x‖ ≤ C) :
    Tendsto (fun i => ∫ s, φ (s-A i)*slopeMean μ s (H i)) l (𝓝 (∫ d, φ d ∂μ)) := by
  have ht : Tendsto (fun i => ∫ d, kernelTest φ (A i) (H i) d ∂μ) l (𝓝 (∫ d, φ d ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun _ => (kernelTest_measurable hc.measurable _ _).aestronglyMeasurable)
      ?_ (integrable_const _) (ae_of_all _ (kernelTest_limit hH hA hc hb))
    exact (hH.eventually eventually_mem_nhdsWithin).mono fun _ hi =>
      ae_of_all _ (fun _ => kernelTest_bound φ hb _ _ hi)
  apply ht.congr'
  filter_upwards [hH.eventually eventually_mem_nhdsWithin] with i hi
  exact (slopeMean_test μ hc.measurable hb _ hi).symm

end Directions.Mantle
