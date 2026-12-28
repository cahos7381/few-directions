module

public import Directions.Rigidity.Mantle27SetLimit

/-!
# Sequential weak-star compactness for bounded densities
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f g w : X → ℝ} {S T : Set X} {z : ℕ → X → ℝ}

/-- Convergence against every integrable function. The functions being tested
will usually be fractions or differences of fractions. -/
def WeakTests (μ : Measure X) (z : ℕ → X → ℝ) (f : X → ℝ) : Prop :=
  ∀ g : X → ℝ, Integrable g μ →
    Tendsto (fun n => ∫ x, g x * z n x ∂μ) atTop (𝓝 (∫ x, g x * f x ∂μ))

omit [IsFiniteMeasure μ] in
theorem Box.integrable_prod (hf : Box μ f) (hg : Integrable g μ) :
    Integrable (fun x => g x * f x) μ :=
  hg.mul_bdd hf.measurable.aestronglyMeasurable hf.bound

omit [IsFiniteMeasure μ] in
theorem Box.test_lip (hf : Box μ f) (g w : Lp ℝ 1 μ) :
    dist (∫ x, g x*f x ∂μ) (∫ x, w x*f x ∂μ) ≤ dist g w := by
  have hg := L1.integrable_coeFn g
  have hw := L1.integrable_coeFn w
  rw [dist_eq_norm,← integral_sub (hf.integrable_prod hg) (hf.integrable_prod hw),
    L1.dist_eq_integral_dist]
  simp_rw [dist_eq_norm]
  apply norm_integral_le_of_norm_le (hg.sub' hw).norm
  filter_upwards [hf.bound] with x hx
  rw [← sub_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hx

omit [IsFiniteMeasure μ] in
theorem bounded_test_closed (hz : ∀ n, Box μ (z n)) (hf : Box μ f) :
    IsClosed {g : Lp ℝ 1 μ |
      Tendsto (fun n => ∫ x, g x * z n x ∂μ) atTop (𝓝 (∫ x, g x * f x ∂μ))} := by
  apply isClosed_of_closure_subset
  intro g hg
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨w,hw,hgw⟩ := Metric.mem_closure_iff.mp hg (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp hw (ε/3) (by positivity)] with n hn
  have h₁ := ((hz n).test_lip g w).trans_lt hgw
  have h₂ := (hf.test_lip g w).trans_lt hgw
  rw [dist_comm] at h₂
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add (add_lt_add h₁ hn) h₂).trans_eq (by ring))

omit [IsFiniteMeasure μ] in
theorem WeakTests.of_sets (hz : ∀ n, Box μ (z n)) (hf : Box μ f)
    (hs : ∀ S, MeasurableSet S →
      Tendsto (fun n => ∫ x in S, z n x ∂μ) atTop (𝓝 (∫ x in S, f x ∂μ))) :
    WeakTests μ z f := by
  intro g hg
  refine Integrable.induction (μ := μ) (fun g =>
    Tendsto (fun n => ∫ x, g x*z n x ∂μ) atTop (𝓝 (∫ x, g x*f x ∂μ)))
    ?_ ?_ (bounded_test_closed hz hf) ?_ hg
  · intro c S hm _
    have he (v : X → ℝ) :
        (∫ x, S.indicator (fun _ => c) x*v x ∂μ) = c * ∫ x in S, v x ∂μ := by
      rw [← integral_const_mul,← integral_indicator hm]
      exact integral_congr_ae (ae_of_all _ (fun _ => (indicator_mul_left _ _ _).symm))
    simp_rw [he]
    exact (hs _ hm).const_mul _
  · intro u v _ hu hv h₁ h₂
    have he (w : X → ℝ) (hw : Box μ w) :
        (∫ x, (u+v) x*w x ∂μ) = (∫ x, u x*w x ∂μ) + ∫ x, v x*w x ∂μ := by
      simp only [Pi.add_apply,add_mul]
      exact integral_add (hw.integrable_prod hu) (hw.integrable_prod hv)
    simp_rw [he _ hf,he _ (hz _)]
    exact h₁.add h₂
  intro u v he _ h
  have he' (w : X → ℝ) : (∫ x, v x*w x ∂μ) = ∫ x, u x*w x ∂μ :=
    integral_congr_ae (he.symm.mul (EventuallyEq.refl _ w))
  simp_rw [he']
  exact h

theorem Fraction.weak_compact [IsSeparable μ] (hz : ∀ n, Fraction μ (z n)) :
    ∃ (k : ℕ → ℕ) (f : X → ℝ), StrictMono k ∧ Fraction μ f ∧ WeakTests μ (z ∘ k) f := by
  obtain ⟨k,f,hk,hf,hs⟩ := Fraction.compact_sets hz
  exact ⟨k,f,hk,hf,WeakTests.of_sets (fun _ => (hz _).box) hf.box hs⟩

end Directions.Mantle
