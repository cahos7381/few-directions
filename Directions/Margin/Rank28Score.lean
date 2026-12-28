module

public import Directions.Margin.Rank28Balance

/-!
# A real symmetric kernel with balanced half-line integrals
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ComplexConjugate

namespace Directions.Rank28

open Complex

variable (μ : Measure ℝ)

def cosine (μ : Measure ℝ) (x y : ℝ) : ℝ := (color μ x * conj (color μ y)).re
def score (μ : Measure ℝ) (x y : ℝ) : ℝ := cosine μ x y + 1/3

theorem cosine_bound (x y : ℝ) : |cosine μ x y| ≤ 1 := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,norm_conj,color_norm,color_norm,one_mul]

theorem score_bound (x y : ℝ) : |score μ x y| ≤ 2 := by
  unfold score
  exact (abs_add_le _ _).trans (by have := cosine_bound μ x y;norm_num;linarith)

theorem score_symm (x y : ℝ) : score μ y x=score μ x y := by
  simp only [score,cosine,mul_re,conj_re,conj_im]
  ring

variable [IsProbabilityMeasure μ]

theorem cosine_measurable : Measurable (fun p : ℝ × ℝ => cosine μ p.1 p.2) := by
  have := color_measurable μ
  unfold cosine
  fun_prop

theorem score_measurable : Measurable (fun p : ℝ × ℝ => score μ p.1 p.2) :=
  (cosine_measurable μ).add measurable_const

theorem product_integrable (x : ℝ) : Integrable (fun y => color μ x * conj (color μ y)) μ := by
  have h := color_measurable μ
  refine (integrable_const (μ:=μ) (1 : ℝ)).mono' (by fun_prop) ?_
  exact ae_of_all _ (fun y => by rw [norm_mul,norm_conj,color_norm,color_norm,one_mul])

theorem cosine_integrable (x : ℝ) : Integrable (cosine μ x) μ :=
  Complex.reCLM.integrable_comp (product_integrable μ x)

theorem score_integrable (x : ℝ) : Integrable (score μ x) μ :=
  (cosine_integrable μ x).add (integrable_const _)

theorem score_integral (x : ℝ) (s : Set ℝ) :
    ∫ y in s, score μ x y ∂μ =
      (color μ x * conj (∫ y in s, color μ y ∂μ)).re + μ.real s/3 := by
  unfold score
  rw [integral_add (cosine_integrable μ x).integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul,← integral_conj,
    ← integral_const_mul,← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (product_integrable μ x).integrableOn]
  simp only [cosine,Complex.reCLM_apply]
  ring

theorem score_equal [NullSingletonClass μ] (x : ℝ) :
    ∫ y in Iio x, score μ x y ∂μ = ∫ y in Ioi x, score μ x y ∂μ := by
  rw [← integral_Iic_eq_integral_Iio,score_integral,score_integral,color_left,color_right,
    primitive_zero,primitive_one,← compl_Iic,measureReal_compl measurableSet_Iic,total]
  have h := balance (rank_mem μ x)
  change 6 * (color μ x * conj (primitive (rank μ x))).re + (2 * μ.real (Iic x) - 1) = 0 at h
  rw [map_sub,map_sub,map_neg,mul_sub,mul_sub,mul_neg,sub_re,sub_re,neg_re]
  linarith

end Directions.Rank28
