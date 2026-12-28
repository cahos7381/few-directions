module

public import Directions.Rigidity.Mantle27Response

/-!
# Strong convergence from one-sided weak tests
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f g w : X → ℝ} {S T : Set X} {z : ℕ → X → ℝ} {C : ℝ}
  {K : X → X → ℝ} {Q : ℕ → X → X → ℝ}
variable {𝒜 : Set (Set X)} {U : Set X → X → ℝ}
variable {R : (X → ℝ) → X → ℝ}

variable {u : ℕ → X → ℝ}

omit [IsFiniteMeasure μ] in
theorem weak_complement (hz : ∀ n, Fraction μ (z n)) (hf : Fraction μ f)
    (hw : WeakTests μ z f) :
    WeakTests μ (fun n x => 1-z n x) (fun x => 1-f x) := by
  intro g hg
  simp only [mul_sub,mul_one]
  simp_rw [integral_sub hg ((hz _).box.integrable_prod hg),
    integral_sub hg (hf.box.integrable_prod hg)]
  exact (hw g hg).const_sub _

theorem dual_norm_vanish [IsSeparable μ]
    (hu : ∀ n, Integrable (u n) μ) (hm : ∀ n, Measurable (u n))
    (ht : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop → ∀ (z : ℕ → X → ℝ) (f : X → ℝ),
      (∀ n, Fraction μ (z n)) → Fraction μ f → WeakTests μ z f →
      Tendsto (fun n => ∫ x, u (k n) x * z n x ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖u n x‖ ∂μ) atTop (𝓝 0) := by
  let z := fun n => mark {x | 0 ≤ u n x}
  have hz (n) : Fraction μ (z n) := fraction_mark (measurableSet_le measurable_const (hm n))
  have he (n : ℕ) : (∫ x, ‖u n x‖ ∂μ) =
      (∫ x, u n x * z n x ∂μ) - ∫ x, u n x * (1-z n x) ∂μ := by
    rw [← integral_sub ((hz n).box.integrable_prod (hu n))
      ((hz n).complement.box.integrable_prod (hu n))]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    rcases le_or_gt 0 (u n x) with hx|hx
    · simp [z,mark,hx,Real.norm_eq_abs,abs_of_nonneg hx]
    simp [z,mark,hx.not_ge,Real.norm_eq_abs,abs_of_neg hx]
  apply tendsto_of_subseq_tendsto
  intro k hk
  obtain ⟨j,f,hj,hf,hw⟩ := Fraction.weak_compact (fun n => hz (k n))
  have h₁ := ht (k ∘ j) (hk.comp hj.tendsto_atTop) _ _ (fun _ => hz _) hf hw
  have h₂ := ht (k ∘ j) (hk.comp hj.tendsto_atTop) _ _ (fun _ => (hz _).complement)
    hf.complement (weak_complement (fun _ => hz _) hf hw)
  refine ⟨j,?_⟩
  rw [← sub_self (0:ℝ)]
  exact (h₁.sub h₂).congr (fun _ => (he _).symm)

theorem RowLimits.strong [IsSeparable μ] (h : RowLimits μ Q C 𝒜 U)
    (hr : Means μ C 𝒜 U R) (hf : Fraction μ f) :
    StrongTests μ (fun n => potential μ (Q n) f) (response C R f) := by
  have hi (n) := integrable_potential (h.terms n).integrable hf.box
  have hi' : Integrable (response C R f) μ := (hr f hf).fraction.integrable.const_mul C
  refine ⟨hi,hi',?_⟩
  apply dual_norm_vanish (u := fun n x => potential μ (Q n) f x - response C R f x)
    (fun n => (hi n).sub' hi') (fun n =>
      ((h.terms n).measurable_potential hf).sub ((hr f hf).fraction.measurable.const_mul C))
  intro k hk z g hz hg hw
  have ht := (h.reindex hk).pair hr hz hg hf hw
  rw [h.symmetric hr hg hf] at ht
  have he := ht.sub (hw _ hi')
  rw [rowPair,sub_self] at he
  apply he.congr'
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply,interact_eq_potential (h.terms _).integrable (hz _).box hf.box,
    sub_mul,integral_sub ((hz _).box.integrable_prod (hi _)) ((hz _).box.integrable_prod hi')]

end Directions.Mantle
