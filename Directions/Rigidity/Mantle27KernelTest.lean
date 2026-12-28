module

public import Directions.Reduction.Mantle27Mixture

/-!
# Moving bounded tests against the logarithmic kernel
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


variable {h s a d C : ℝ} {φ : ℝ → ℝ}

theorem slopeKernel_measurable (h : ℝ) : Measurable (slopeKernel h) := by
  unfold slopeKernel
  fun_prop

theorem slopeKernel_flip (h s d : ℝ) : slopeKernel h (s-d) = slopeKernel h (d-s) := by
  rw [slopeKernel,slopeKernel,← neg_sub s d,div_neg,neg_sq]

theorem slopeKernel_mass (hh : 0 < h) : (∫ x, slopeKernel h x) = 1 := by
  rw [← integral_sub_left_eq_self _ volume 0]
  exact slopeMean_volume 0 hh

theorem slopeKernel_shift (hh : 0 < h) (d : ℝ) :
    Integrable (fun s => slopeKernel h (s-d)) := by
  simp_rw [slopeKernel_flip h _ d]
  exact (BoxData.volume d).kernel_integrable hh

theorem slopeKernel_integrable (hh : 0 < h) : Integrable (slopeKernel h) := by
  simpa using slopeKernel_shift hh 0

theorem slopeKernel_scale (hh : 0 < h) (x : ℝ) :
    slopeKernel h (h*x) = h⁻¹ * slopeKernel 1 x := by
  rw [slopeKernel,slopeKernel,show h/(h*x) = 1/x by rw [div_mul_eq_div_div,div_self hh.ne']]
  ring

/-- The center is d and a is an independent horizontal shift of the test. -/
def kernelTest (φ : ℝ → ℝ) (a h d : ℝ) := ∫ s, φ (s-a) * slopeKernel h (s-d)

theorem kernelTest_scale (φ : ℝ → ℝ) (a d : ℝ) (hh : 0 < h) :
    kernelTest φ a h d = ∫ x, φ (h*x+d-a) * slopeKernel 1 x := by
  have he := Measure.integral_comp_mul_left
    (fun x => φ (x+d-a) * slopeKernel h x) h
  simp only [slopeKernel_scale hh,abs_of_pos (inv_pos.mpr hh),smul_eq_mul,
    mul_left_comm _ h⁻¹ _,integral_const_mul] at he
  rw [kernelTest,← integral_add_right_eq_self _ d]
  simp only [add_sub_cancel_right]
  exact mul_left_cancel₀ (inv_ne_zero hh.ne') he.symm

theorem kernelTest_bound (φ : ℝ → ℝ) (hb : ∀ x, ‖φ x‖ ≤ C) (a d : ℝ) (hh : 0 < h) :
    ‖kernelTest φ a h d‖ ≤ C := by
  rw [kernelTest_scale φ a d hh]
  have hi := (slopeKernel_integrable zero_lt_one).const_mul C
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ (fun x => ?_))).trans ?_
  · rw [norm_mul,Real.norm_eq_abs (slopeKernel 1 x),
      abs_of_nonneg (slopeKernel_nonneg zero_lt_one _)]
    exact mul_le_mul_of_nonneg_right (hb _) (slopeKernel_nonneg zero_lt_one _)
  · rw [integral_const_mul,slopeKernel_mass zero_lt_one,mul_one]

theorem kernelTest_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {H A : ι → ℝ} (hH : Tendsto H l (𝓝[>] 0)) (hA : Tendsto A l (𝓝 0))
    (hc : Continuous φ) (hb : ∀ x, ‖φ x‖ ≤ C) (d : ℝ) :
    Tendsto (fun i => kernelTest φ (A i) (H i) d) l (𝓝 (φ d)) := by
  have ht : Tendsto (fun i => ∫ x, φ (H i*x+d-A i) * slopeKernel 1 x)
      l (𝓝 (∫ x, φ d * slopeKernel 1 x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => C*slopeKernel 1 x)
    · exact Eventually.of_forall fun _ =>
        ((hc.measurable.comp (by fun_prop)).mul (slopeKernel_measurable _)).aestronglyMeasurable
    · refine Eventually.of_forall (fun _ => ae_of_all _ (fun x => ?_))
      rw [norm_mul,Real.norm_eq_abs (slopeKernel 1 x),
        abs_of_nonneg (slopeKernel_nonneg zero_lt_one _)]
      exact mul_le_mul_of_nonneg_right (hb _) (slopeKernel_nonneg zero_lt_one _)
    · exact (slopeKernel_integrable zero_lt_one).const_mul C
    · refine ae_of_all _ fun x => ?_
      have he : Tendsto (fun i => H i*x+d-A i) l (𝓝 d) := by
        simpa using (((tendsto_nhds_of_tendsto_nhdsWithin hH).mul_const x).add_const d).sub hA
      exact ((hc.tendsto d).comp he).mul_const _
  rw [integral_const_mul,slopeKernel_mass zero_lt_one,mul_one] at ht
  apply ht.congr'
  filter_upwards [hH.eventually eventually_mem_nhdsWithin] with i hi
  exact (kernelTest_scale φ _ _ hi).symm

end Directions.Mantle
