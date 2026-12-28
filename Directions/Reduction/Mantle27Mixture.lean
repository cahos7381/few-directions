module

public import Directions.Reduction.Mantle27Balls

/-!
# Passage from box differentiation to the logarithmic normal derivative
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


variable {μ : Measure ℝ} {s r L h C : ℝ}

theorem radius_ae : ∀ᵐ r ∂radii, 0 < r := ae_restrict_mem measurableSet_Ioi

theorem radiusDensity_measurable : Measurable radiusDensity := by
  unfold radiusDensity
  fun_prop

theorem radius_bound (hC : ∀ r, 0 < r → boxMean μ s r ≤ C) (hh : 0 < h) :
    ∀ᵐ r ∂radii, ‖radiusDensity r * boxMean μ s (h*r)‖ ≤ radiusDensity r * C := by
  filter_upwards [radius_ae] with r hr
  have h₁ := radiusDensity_nonneg r
  have h₂ := boxMean_nonneg μ s (mul_pos hh hr)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h₁ h₂)]
  exact mul_le_mul_of_nonneg_left (hC _ (mul_pos hh hr)) h₁

theorem radius_mean_measurable (μ : Measure ℝ) (s h : ℝ) :
    Measurable (fun r => radiusDensity r * boxMean μ s (h*r)) :=
  radiusDensity_measurable.mul ((boxMean_measurable μ s).comp
    (measurable_const.mul measurable_id))

def mixedKernel (s h : ℝ) (r d : ℝ) := radiusDensity r * boxKernel (h*r) (s-d)

theorem mixedKernel_measurable (s h : ℝ) :
    Measurable (Function.uncurry (mixedKernel s h)) := by
  unfold Function.uncurry mixedKernel boxKernel
  apply Measurable.mul (radiusDensity_measurable.comp measurable_fst)
  apply Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const

theorem mixedKernel_integral [IsLocallyFiniteMeasure μ] (s h r : ℝ) :
    (∫ d, mixedKernel s h r d ∂μ) = radiusDensity r * boxMean μ s (h*r) := by
  unfold mixedKernel
  rw [integral_const_mul,boxMean_integral]

theorem BoxData.mixed_integrable [IsLocallyFiniteMeasure μ] (hs : BoxData μ s L)
    (hh : 0 < h) :
    Integrable (Function.uncurry (mixedKernel s h)) (radii.prod μ) := by
  obtain ⟨C,hC⟩ := hs.bound
  rw [integrable_prod_iff (mixedKernel_measurable s h).aestronglyMeasurable]
  refine ⟨ae_of_all _ (fun r => (boxMean_integrable s (h*r)).const_mul (radiusDensity r)),?_⟩
  have hn (r d : ℝ) : ‖mixedKernel s h r d‖ = mixedKernel s h r d :=
    (Real.norm_eq_abs _).trans (abs_of_nonneg (mul_nonneg
      (radiusDensity_nonneg _) (boxKernel_nonneg _ _)))
  simp only [Function.uncurry_apply_pair,hn,mixedKernel_integral]
  exact (radiusDensity_integrable.mul_const C).mono'
    (radius_mean_measurable _ _ _).aestronglyMeasurable (radius_bound hC hh)

theorem BoxData.kernel_integrable [IsLocallyFiniteMeasure μ] (hs : BoxData μ s L)
    (hh : 0 < h) : Integrable (fun d => slopeKernel h (s-d)) μ := by
  apply (hs.mixed_integrable hh).integral_prod_right.congr
  filter_upwards [hs.no_atom] with d hd
  exact slopeKernel_mixture hh hd

def slopeMean (μ : Measure ℝ) (s h : ℝ) := ∫ d, slopeKernel h (s-d) ∂μ

theorem BoxData.kernel_mean [IsLocallyFiniteMeasure μ] (hs : BoxData μ s L)
    (hh : 0 < h) :
    slopeMean μ s h = ∫ r, radiusDensity r * boxMean μ s (h*r) ∂radii := by
  simp_rw [← mixedKernel_integral]
  rw [integral_integral_swap (hs.mixed_integrable hh)]
  exact integral_congr_ae (hs.no_atom.mono (fun _ hd => (slopeKernel_mixture hh hd).symm))

theorem BoxData.kernel_limit [IsLocallyFiniteMeasure μ] (hs : BoxData μ s L) :
    Tendsto (slopeMean μ s) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨C,hC⟩ := hs.bound
  have ht : Tendsto (fun h => ∫ r, radiusDensity r * boxMean μ s (h*r) ∂radii)
      (𝓝[>] 0) (𝓝 (∫ r, radiusDensity r * L ∂radii)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun r => radiusDensity r * C)
      (Eventually.of_forall fun _ => (radius_mean_measurable _ _ _).aestronglyMeasurable)
      (eventually_mem_nhdsWithin.mono fun _ hh => radius_bound hC hh)
      (radiusDensity_integrable.mul_const C) ?_
    filter_upwards [radius_ae] with r hr
    have hu : Tendsto (fun h : ℝ => h*r) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_,eventually_mem_nhdsWithin.mono (fun _ hh => mul_pos hh hr)⟩
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_id.fun_mul continuous_const : Continuous (fun h : ℝ => h*r)).tendsto 0)
        (s := Ioi 0))
    exact tendsto_const_nhds.mul (hs.limit.comp hu)
  rw [integral_mul_const,radiusDensity_integral,one_mul] at ht
  exact ht.congr' (eventually_mem_nhdsWithin.mono (fun _ hh => (hs.kernel_mean hh).symm))

theorem slopeMean_ae (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ s : ℝ, Tendsto (slopeMean μ s) (𝓝[>] 0) (𝓝 ((μ.rnDeriv volume s).toReal)) :=
  (boxData_ae μ).mono fun _ hs => hs.kernel_limit

theorem slopeMean_volume (s : ℝ) (hh : 0 < h) : slopeMean volume s h = 1 := by
  rw [(BoxData.volume s).kernel_mean hh]
  refine (integral_congr_ae ?_).trans radiusDensity_integral
  filter_upwards [radius_ae] with r hr
  rw [boxMean,Real.volume_real_closedBall (mul_pos hh hr).le,div_self (by positivity),mul_one]

end Directions.Mantle
