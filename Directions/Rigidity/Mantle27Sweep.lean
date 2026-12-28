module

public import Directions.Rigidity.Mantle27Horizontal

/-!
# Three limits for a symmetric family of displacements
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
  {u v : Ω → ℝ} {F φ : ℝ → ℝ} {K : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- The upper semicircle is one example. Symmetry in the horizontal
displacement will be imposed by adding the reflected test. -/
structure Sweep (ρ : Measure Ω) (u v : Ω → ℝ) : Prop where
  first : Measurable u
  second : Measurable v
  horizontal : ∀ᵐ w ∂ρ, |u w| ≤ 1
  vertical : ∀ᵐ w ∂ρ, 0 < v w ∧ v w ≤ 1
  positive : 0 < ∫ w, v w ∂ρ

theorem Sweep.flip (h : Sweep ρ u v) : Sweep ρ (fun w => -u w) v :=
  ⟨h.first.neg,h.second,h.horizontal.mono fun _ hu => by simpa using hu,
    h.vertical,h.positive⟩

theorem Sweep.abs_second (h : Sweep ρ u v) : ∀ᵐ w ∂ρ, ‖v w‖ ≤ 1 := by
  filter_upwards [h.vertical] with w hw
  rw [Real.norm_eq_abs,abs_of_pos hw.1]
  exact hw.2

theorem Sweep.mean_horizontal [IsFiniteMeasure ρ] (h : Sweep ρ u v) (hf : FlatTest φ K)
    (hm : Measurable F) (hi : Integrable F) :
    Tendsto (fun t => ∫ w, Mantle.horizontal F φ t (u w) ∂ρ) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t => ∫ w, Mantle.horizontal F φ t (u w) ∂ρ)
      (𝓝[>] 0) (𝓝 (∫ _w, (0:ℝ) ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => ∫ x, ‖F x‖ * (2*K)) (Eventually.of_forall fun _ =>
        ((hf.horizontal_measurable hm _).comp h.first).aestronglyMeasurable)
      ?_ (integrable_const _) (h.horizontal.mono fun _ hu => hf.horizontal_zero hi hu)
    exact eventually_mem_nhdsWithin.mono fun _ ht =>
      h.horizontal.mono fun _ hu => hf.horizontal_bound hi ht hu
  simpa using ht

def kernelPush (μ : Measure ℝ) (φ : ℝ → ℝ) (t a b : ℝ) :=
  ∫ x, φ (x-t*a) * slopeMean μ x (t*b)

def massPush (μ : Measure ℝ) (φ : ℝ → ℝ) (t a : ℝ) :=
  ∫ x, φ (x-t*a) ∂μ

theorem massPush_bound (μ : Measure ℝ) [IsFiniteMeasure μ] (hf : FlatTest φ K) (t a : ℝ) :
    ‖massPush μ φ t a‖ ≤ μ.real univ := by
  simpa only [one_mul,massPush] using norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun x => φ (x-t*a)) (ae_of_all _ (fun _ => hf.bound _))

theorem kernelPush_bound (μ : Measure ℝ) [IsFiniteMeasure μ] (hf : FlatTest φ K)
    {t a b : ℝ} (ht : 0 < t) (hb : 0 < b) :
    ‖kernelPush μ φ t a b‖ ≤ μ.real univ := by
  rw [kernelPush,slopeMean_test μ hf.continuous.measurable hf.bound _ (mul_pos ht hb)]
  simpa only [one_mul] using norm_integral_le_of_norm_le_const (μ := μ)
    (f := kernelTest φ (t*a) (t*b)) (ae_of_all _ (fun _ =>
      kernelTest_bound φ hf.bound _ _ (mul_pos ht hb)))

theorem slopeMean_joint (μ : Measure ℝ) [SFinite μ] :
    Measurable (Function.uncurry (slopeMean μ)) := by
  have h : Measurable (Function.uncurry
      (fun p : ℝ × ℝ => fun d => slopeKernel p.2 (p.1-d))) := by
    unfold Function.uncurry slopeKernel
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem Sweep.mass_measurable (h : Sweep ρ u v) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hf : FlatTest φ K) (t : ℝ) :
    Measurable (fun w => v w * massPush μ φ t (u w)) := by
  have hm := hf.continuous.measurable
  have hu := h.first
  have hi : Measurable (Function.uncurry (fun w x => φ (x-t*u w))) := by
    unfold Function.uncurry
    fun_prop
  exact h.second.mul (hi.stronglyMeasurable.integral_prod_right.measurable)

theorem Sweep.kernel_measurable (h : Sweep ρ u v) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hf : FlatTest φ K) (t : ℝ) :
    Measurable (fun w => v w * kernelPush μ φ t (u w) (v w)) := by
  have hm := hf.continuous.measurable
  have hu := h.first
  have hi : Measurable (Function.uncurry
      (fun w x => φ (x-t*u w) * slopeMean μ x (t*v w))) :=
    (hm.comp (measurable_snd.sub (measurable_const.mul (hu.comp measurable_fst)))).mul
      ((slopeMean_joint μ).comp (measurable_snd.prodMk
        (measurable_const.mul (h.second.comp measurable_fst))))
  exact h.second.mul (hi.stronglyMeasurable.integral_prod_right.measurable)

end Directions.Mantle
