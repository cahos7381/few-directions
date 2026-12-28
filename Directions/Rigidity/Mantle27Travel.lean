module

public import Directions.Rigidity.Mantle27SweepRule

/-!
# Integrable tests with a parameter-dependent horizontal translation
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
  {u v : Ω → ℝ} {F φ : ℝ → ℝ} {K : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

variable {t a C : ℝ} {g : Ω → ℝ → ℝ}

/-- The test is fixed in the outer variable before translation. -/
def travel (u : Ω → ℝ) (φ : ℝ → ℝ) (t : ℝ) (g : Ω → ℝ → ℝ) (p : Ω × ℝ) :=
  φ p.2 * g p.1 (p.2+t*u p.1)

omit [MeasurableSpace Ω] in
theorem travel_move (u : Ω → ℝ) (φ : ℝ → ℝ) (t : ℝ) (g : Ω → ℝ → ℝ) (w : Ω) :
    (∫ x, travel u φ t g (w,x)) = ∫ x, φ (x-t*u w)*g w x := by
  rw [← integral_sub_right_eq_self _ (t*u w)]
  simp only [travel,sub_add_cancel]

theorem FlatTest.fixed (hf : FlatTest φ K) (hF : Integrable F) (a : ℝ) :
    Integrable (fun x => φ (x-a)*F x) :=
  hF.bdd_mul (hf.continuous.measurable.comp
    (measurable_id.sub measurable_const)).aestronglyMeasurable (ae_of_all _ fun _ => hf.bound _)

theorem FlatTest.travel_integrable (hf : FlatTest φ K) (hu : Measurable u)
    (t : ℝ) (hm : Measurable (Function.uncurry g))
    (hi : ∀ᵐ w ∂ρ, Integrable (g w) ∧ (∫ x, ‖g w x‖) ≤ C) :
    Integrable (travel u φ t g) (ρ.prod volume) := by
  have ht : Measurable (travel u φ t g) :=
    (hf.continuous.measurable.comp measurable_snd).mul
      (hm.comp (measurable_fst.prodMk (measurable_snd.add
        (measurable_const.mul (hu.comp measurable_fst)))))
  rw [integrable_prod_iff ht.aestronglyMeasurable]
  constructor
  · filter_upwards [hi] with w hw
    exact (hw.1.comp_add_right (t*u w)).bdd_mul hf.continuous.aestronglyMeasurable
      (ae_of_all _ hf.bound)
  apply (integrable_const C).mono'
    ht.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  filter_upwards [hi] with w hw
  apply (norm_integral_le_of_norm_le (hw.1.norm.comp_add_right (t*u w)) ?_).trans
  · rw [integral_add_right_eq_self (fun x => ‖g w x‖)]
    exact hw.2
  refine ae_of_all _ fun x => ?_
  rw [norm_norm,travel,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hf.bound _)

theorem FlatTest.travel_fixed (hf : FlatTest φ K) (hu : Measurable u)
    (t : ℝ) (hm : Measurable F) (hi : Integrable F) :
    Integrable (travel u φ t (fun _ => F)) (ρ.prod volume) :=
  hf.travel_integrable hu t (hm.comp measurable_snd) (C := ∫ x, ‖F x‖)
    (ae_of_all _ fun _ => ⟨hi,le_rfl⟩)

theorem slopeMean_norm (μ : Measure ℝ) [IsFiniteMeasure μ] (ht : 0 < t) :
    (∫ x, ‖slopeMean μ x t‖) = μ.real univ := by
  have hn (x : ℝ) : 0 ≤ slopeMean μ x t := integral_nonneg fun _ => slopeKernel_nonneg ht _
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (hn _)]
  unfold slopeMean
  rw [integral_integral_swap (f := fun x d => slopeKernel t (x-d))
    (slope_bivariate_integrable μ ht)]
  simp_rw [integral_sub_right_eq_self (slopeKernel t),slopeKernel_mass ht]
  rw [integral_const,smul_eq_mul,mul_one]

theorem Sweep.travel_kernel (hs : Sweep ρ u v) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hf : FlatTest φ K) (ht : 0 < t) :
    Integrable (travel u φ t (fun w x => slopeMean μ x (t*v w))) (ρ.prod volume) := by
  apply hf.travel_integrable hs.first t _ (C := μ.real univ)
  · filter_upwards [hs.vertical] with w hw
    exact ⟨slopeMean_integrable μ (mul_pos ht hw.1),(slopeMean_norm μ (mul_pos ht hw.1)).le⟩
  exact (slopeMean_joint μ).comp (measurable_snd.prodMk
    (measurable_const.mul (hs.second.comp measurable_fst)))

end Directions.Mantle
