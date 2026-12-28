module

public import Directions.Margin.Rank28Flux

/-!
# A universal continuous unit-vector coloring with exact factor one third
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ComplexConjugate

namespace Directions.Rank28

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem gap_integrable (hi : Integrable id μ) :
    Integrable (fun p : ℝ × ℝ => |p.1-p.2|) (μ.prod μ) :=
  ((hi.comp_fst μ).sub (hi.comp_snd μ)).abs

theorem colored_integrable (hi : Integrable id μ) :
    Integrable (fun p : ℝ × ℝ => |p.1-p.2| * cosine μ p.1 p.2) (μ.prod μ) := by
  apply (gap_integrable μ hi).mono'
  · exact (Measurable.mul (by fun_prop) (cosine_measurable μ)).aestronglyMeasurable
  exact ae_of_all _ fun p => by
    rw [Real.norm_eq_abs,abs_mul,abs_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (cosine_bound μ p.1 p.2)

theorem exact_third [NullSingletonClass μ] (hi : Integrable id μ) :
    (∫ x, ∫ y, |x-y| * cosine μ x y ∂μ ∂μ) = -(∫ x, ∫ y, |x-y| ∂μ ∂μ) / 3 := by
  have h : ∫ p : ℝ × ℝ, |p.1-p.2| * score μ p.1 p.2 ∂μ.prod μ = 0 := by
    simp_rw [← signed_add]
    rw [integral_add (signed_integrable μ hi) (signed_swap_integrable μ hi),
      integral_prod_swap,signed_zero μ hi,add_zero]
  simp only [score,mul_add] at h
  rw [integral_add (colored_integrable μ hi) ((gap_integrable μ hi).mul_const (1/3)),
    integral_mul_const,integral_prod _ (colored_integrable μ hi),
    integral_prod _ (gap_integrable μ hi)] at h
  linarith

/-- One coloring works simultaneously for all atomless real probability measures
with finite first moment. The rank uses the closed lower ray. -/
theorem exists_rank :
    ∃ Z : ℝ → ℂ, Continuous Z ∧ (∀ t, ‖Z t‖ = 1) ∧
      ∀ μ : Measure ℝ, IsProbabilityMeasure μ → NullSingletonClass μ →
        Integrable id μ →
        (∫ x, ∫ y, |x-y| * (Z (μ.real (Iic x)) * conj (Z (μ.real (Iic y)))).re ∂μ ∂μ) =
          -(∫ x, ∫ y, |x-y| ∂μ ∂μ) / 3 := by
  refine ⟨vector,vector_cont,vector_norm,?_⟩
  intro ν hν ha hi
  exact exact_third ν hi

end Directions.Rank28
