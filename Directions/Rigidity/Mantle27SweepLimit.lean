module

public import Directions.Rigidity.Mantle27Sweep

/-!
# Averaging the moving tests before approaching the real line
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
  {u v : Ω → ℝ} {F φ : ℝ → ℝ} {K : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem scale_limit (a : ℝ) : Tendsto (fun t : ℝ => t*a) (𝓝[>] 0) (𝓝 0) := by
  simpa using (tendsto_nhdsWithin_of_tendsto_nhds
    ((continuous_id.fun_mul continuous_const : Continuous (fun t : ℝ => t*a)).tendsto 0)
    (s := Ioi 0))

theorem massPush_limit (μ : Measure ℝ) [IsFiniteMeasure μ] (hf : FlatTest φ K) (a : ℝ) :
    Tendsto (fun t => massPush μ φ t a) (𝓝[>] 0) (𝓝 (∫ x, φ x ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun _ => (hf.continuous.measurable.comp
      (measurable_id.sub measurable_const)).aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => hf.bound _)
    (integrable_const _) ?_
  refine ae_of_all _ fun x => ?_
  have ht : Tendsto (fun t => x-t*a) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub (scale_limit a)
  exact (hf.continuous.tendsto x).comp ht

theorem kernelPush_limit (μ : Measure ℝ) [IsFiniteMeasure μ] (hf : FlatTest φ K)
    (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t => kernelPush μ φ t a b) (𝓝[>] 0) (𝓝 (∫ x, φ x ∂μ)) := by
  apply slopeMean_test_limit μ _ (scale_limit _) hf.continuous hf.bound
  exact tendsto_nhdsWithin_iff.mpr ⟨scale_limit _,eventually_mem_nhdsWithin.mono
    (fun _ ht => mul_pos ht hb)⟩

theorem Sweep.mean_kernel (h : Sweep ρ u v) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hf : FlatTest φ K) :
    Tendsto (fun t => ∫ w, v w * kernelPush μ φ t (u w) (v w) ∂ρ)
      (𝓝[>] 0) (𝓝 ((∫ w, v w ∂ρ) * ∫ x, φ x ∂μ)) := by
  rw [← integral_mul_const]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => μ.real univ)
    (Eventually.of_forall fun _ => (h.kernel_measurable μ hf _).aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [h.abs_second,h.vertical] with w hw hv
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans (kernelPush_bound μ hf ht hv.1)
  exact h.vertical.mono fun _ hw => (kernelPush_limit μ hf _ hw.1).const_mul _

theorem Sweep.mean_mass (h : Sweep ρ u v) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hf : FlatTest φ K) :
    Tendsto (fun t => ∫ w, v w * massPush μ φ t (u w) ∂ρ)
      (𝓝[>] 0) (𝓝 ((∫ w, v w ∂ρ) * ∫ x, φ x ∂μ)) := by
  rw [← integral_mul_const]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => μ.real univ)
    (Eventually.of_forall fun _ => (h.mass_measurable μ hf _).aestronglyMeasurable)
    ?_ (integrable_const _) (ae_of_all _ (fun _ => (massPush_limit μ hf _).const_mul _))
  refine Eventually.of_forall fun _ => ?_
  filter_upwards [h.abs_second] with w hw
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans (massPush_bound μ hf _ _)

end Directions.Mantle
