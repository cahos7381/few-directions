module

public import Directions.Margin.Rank28Derivative

/-!
# A pointwise balance against the signed rank distribution
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ComplexConjugate

namespace Directions.Rank28

open Complex

variable {t : ℝ} (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem balance (ht : t ∈ Icc (0:ℝ) 1) :
    6 * (vector t * conj (primitive t)).re + (2*t-1) = 0 := by
  rw [vector_eq ht]
  simp only [raw,primitive,mul_re,conj_re,conj_im,Complex.add_re,Complex.ofReal_re,
    I_re,Complex.ofReal_im,Complex.add_im,Complex.mul_I_im,zero_add]
  have he : height t ^ 4 = (1 - abscissa t ^ 2)^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,height_sq ht]
  unfold abscissa at he ⊢
  linear_combination -4*(2*t-1)*he

def color (μ : Measure ℝ) (x : ℝ) : ℂ := vector (rank μ x)

omit [IsProbabilityMeasure μ] in
theorem color_norm (x : ℝ) : ‖color μ x‖=1 := vector_norm _

theorem color_measurable : Measurable (color μ) :=
  vector_cont.measurable.comp (rank_mono μ).measurable

theorem color_integrable : Integrable (color μ) μ := by
  apply (integrable_const (μ:=μ) (1:ℝ)).mono' (color_measurable μ).aestronglyMeasurable
  exact ae_of_all _ (fun x => (color_norm μ x).le)

variable [NullSingletonClass μ]

theorem color_sum : ∫ x, color μ x ∂μ = primitive 1 - primitive 0 := by
  unfold color
  rw [← integral_map (rank_mono μ).measurable.aemeasurable vector_cont.aestronglyMeasurable,
    map_rank]
  exact integrate le_rfl zero_le_one le_rfl

theorem color_left (x : ℝ) :
    ∫ y in Iic x, color μ y ∂μ = primitive (rank μ x) - primitive 0 := by
  unfold color
  rw [← integral_map (rank_mono μ).measurable.aemeasurable vector_cont.aestronglyMeasurable,
    map_left]
  exact integrate le_rfl (rank_mem μ x).1 (rank_mem μ x).2

theorem color_right (x : ℝ) :
    ∫ y in Ioi x, color μ y ∂μ = primitive 1 - primitive (rank μ x) := by
  have h := integral_add_compl (measurableSet_Iic (a:=x)) (color_integrable μ)
  rw [compl_Iic,color_sum,color_left] at h
  exact (eq_sub_of_add_eq' h).trans (by abel)

end Directions.Rank28
