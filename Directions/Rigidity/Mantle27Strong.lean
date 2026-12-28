module

public import Directions.Rigidity.Mantle27Weak
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Strong limits of integral operators and weak convergence of energies
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f g w : X → ℝ} {S T : Set X} {z : ℕ → X → ℝ}

variable {K : X → X → ℝ} {v : ℕ → X → ℝ}

structure StrongTests (μ : Measure X) (v : ℕ → X → ℝ) (g : X → ℝ) : Prop where
  terms : ∀ n, Integrable (v n) μ
  limit : Integrable g μ
  convergence : Tendsto (fun n => ∫ x, ‖v n x-g x‖ ∂μ) atTop (𝓝 0)

omit [IsFiniteMeasure μ] in
theorem StrongTests.weak (h : StrongTests μ v g)
    (hw : WeakTests μ z f) (hz : ∀ n, Box μ (z n)) :
    Tendsto (fun n => ∫ x, v n x * z n x ∂μ) atTop (𝓝 (∫ x, g x * f x ∂μ)) := by
  have he : Tendsto (fun n => (∫ x, v n x * z n x ∂μ) - ∫ x, g x * z n x ∂μ)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm _ h.convergence
    intro n
    rw [← integral_sub ((hz n).integrable_prod (h.terms n)) ((hz n).integrable_prod h.limit)]
    apply norm_integral_le_of_norm_le (((h.terms n).sub' h.limit).norm)
    filter_upwards [(hz n).bound] with x hx
    rw [← sub_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hx
  simpa only [sub_add_cancel,zero_add] using he.add (hw g h.limit)

theorem Box.potential_bound (hf : Box μ f)
    (hi : Integrable (Function.uncurry K) (μ.prod μ)) :
    ∀ᵐ x ∂μ, ‖potential μ K f x‖ ≤ ∫ y, ‖K x y‖ ∂μ := by
  filter_upwards [hi.prod_right_ae] with x hx
  apply norm_integral_le_of_norm_le hx.norm
  filter_upwards [hf.bound] with y hy
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hy

theorem WeakTests.potential_strong (hw : WeakTests μ z f) (hz : ∀ n, Box μ (z n))
    (hf : Box μ f) (hi : Integrable (Function.uncurry K) (μ.prod μ)) :
    StrongTests μ (fun n => potential μ K (z n)) (potential μ K f) := by
  refine ⟨fun n => integrable_potential hi (hz n),integrable_potential hi hf,?_⟩
  have ht : Tendsto (fun n => ∫ x, ‖potential μ K (z n) x - potential μ K f x‖ ∂μ)
      atTop (𝓝 (∫ _x, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => 2*(∫ y, ‖K x y‖ ∂μ)) (Eventually.of_forall fun n =>
        ((integrable_potential hi (hz n)).sub' (integrable_potential hi hf)).norm.aestronglyMeasurable)
      ?_ (hi.norm.integral_prod_left.const_mul _) ?_
    · refine Eventually.of_forall fun n => ?_
      filter_upwards [(hz n).potential_bound hi,hf.potential_bound hi] with x h₁ h₂
      rw [norm_norm,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
    filter_upwards [hi.prod_right_ae] with x hx
    exact tendsto_iff_norm_sub_tendsto_zero.mp (hw (K x) hx)
  simpa using ht

theorem WeakTests.energy (hw : WeakTests μ z f) (hz : ∀ n, Box μ (z n))
    (hf : Box μ f) (hi : Integrable (Function.uncurry K) (μ.prod μ)) :
    Tendsto (fun n => interact μ K (z n) (z n)) atTop (𝓝 (interact μ K f f)) := by
  rw [interact_eq_potential hi hf hf]
  apply ((hw.potential_strong hz hf hi).weak hw hz).congr'
  exact Eventually.of_forall fun n => (interact_eq_potential hi (hz n) (hz n)).symm

theorem WeakTests.objective (hw : WeakTests μ z f) (hz : ∀ n, Box μ (z n))
    (hf : Box μ f) (hi : Integrable (Function.uncurry K) (μ.prod μ))
    (hg : Integrable g μ) :
    Tendsto (fun n => Mantle.objective μ K g (z n)) atTop (𝓝 (Mantle.objective μ K g f)) :=
  (hw.energy hz hf hi).add (hw _ hg)

end Directions.Mantle
