module

public import Directions.Margin.Rank28Score

/-!
# Decomposition of the weighted kernel into balanced terms
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ComplexConjugate

namespace Directions.Rank28

variable (μ : Measure ℝ)

def signed (μ : Measure ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * ((Iio p.1).indicator (score μ p.1) p.2 - (Ioi p.1).indicator (score μ p.1) p.2)

theorem signed_add (p : ℝ × ℝ) :
    signed μ p + signed μ p.swap = |p.1-p.2| * score μ p.1 p.2 := by
  rcases lt_trichotomy p.1 p.2 with h|h|h
  · simp only [signed,Prod.fst_swap,Prod.snd_swap,indicator,mem_Iio,mem_Ioi,h,
      h.not_gt,ite_true,ite_false,score_symm μ p.1 p.2,abs_of_neg (sub_neg.mpr h)]
    ring
  · simp [signed,h]
  simp only [signed,Prod.fst_swap,Prod.snd_swap,indicator,mem_Iio,mem_Ioi,h,
    h.not_gt,ite_true,ite_false,score_symm μ p.1 p.2,abs_of_pos (sub_pos.mpr h)]
  ring

theorem signed_bound (p : ℝ × ℝ) : ‖signed μ p‖ ≤ ‖p.1‖ * 4 := by
  unfold signed
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sub_le ..).trans
  have h (s : Set ℝ) : ‖s.indicator (score μ p.1) p.2‖ ≤ 2 := by
    by_cases h : p.2 ∈ s
    · rw [indicator_of_mem h,Real.norm_eq_abs]
      exact score_bound μ _ _
    rw [indicator_of_notMem h]
    norm_num
  exact (add_le_add (h _) (h _)).trans (by norm_num)

variable [IsProbabilityMeasure μ]

theorem signed_measurable : Measurable (signed μ) := by
  unfold signed indicator
  simp only [mem_Iio,mem_Ioi]
  exact measurable_fst.mul
    ((Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (score_measurable μ)
      measurable_const).sub
      (Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (score_measurable μ)
        measurable_const))

theorem signed_integrable (hi : Integrable id μ) :
    Integrable (signed μ) (μ.prod μ) :=
  ((hi.norm.comp_fst μ).mul_const 4).mono' (signed_measurable μ).aestronglyMeasurable
    (ae_of_all _ (signed_bound μ))

theorem signed_swap_integrable (hi : Integrable id μ) :
    Integrable (fun p => signed μ p.swap) (μ.prod μ) :=
  ((hi.norm.comp_snd μ).mul_const 4).mono'
    ((signed_measurable μ).comp measurable_swap).aestronglyMeasurable
    (ae_of_all _ (fun p => signed_bound μ p.swap))

theorem signed_zero [NullSingletonClass μ] (hi : Integrable id μ) :
    ∫ p, signed μ p ∂μ.prod μ = 0 := by
  rw [integral_prod _ (signed_integrable μ hi)]
  suffices ∀ x, ∫ y, signed μ (x,y) ∂μ = 0 by simp only [this,integral_zero]
  intro x
  simp only [signed]
  rw [integral_const_mul,integral_sub ((score_integrable μ x).indicator measurableSet_Iio)
    ((score_integrable μ x).indicator measurableSet_Ioi),integral_indicator measurableSet_Iio,
    integral_indicator measurableSet_Ioi,score_equal,sub_self,mul_zero]

end Directions.Rank28
