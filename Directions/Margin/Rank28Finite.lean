module

public import Directions.Margin.Rank28Identity

/-!
# Normalization of a finite atomless slice
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ComplexConjugate

namespace Directions.Rank28

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

def mark (μ : Measure ℝ) (x : ℝ) : ℂ :=
  vector (μ.real (Iic x) / μ.real univ)

theorem mark_norm (μ : Measure ℝ) (x : ℝ) : ‖mark μ x‖=1 := vector_norm _

def pair (μ : Measure ℝ) (p : ℝ × ℝ) : ℝ :=
  (mark μ p.1 * conj (mark μ p.2)).re

theorem pair_bound (μ : Measure ℝ) (p : ℝ × ℝ) : |pair μ p| ≤ 1 := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Complex.norm_conj,mark_norm,mark_norm,one_mul]

theorem finite_rank [NullSingletonClass μ] (hi : Integrable id μ) :
    (∫ x, ∫ y, |x-y| * pair μ (x,y) ∂μ ∂μ) = -(∫ x, ∫ y, |x-y| ∂μ ∂μ) / 3 := by
  by_cases h : μ = 0
  · simp [h]
  have : NeZero μ := ⟨h⟩
  have hp : μ univ ≠ 0 := by simpa using h
  let ν := (μ univ)⁻¹ • μ
  have : IsProbabilityMeasure ν := by
    constructor
    rw [show ν = _ from rfl,smul_apply,smul_eq_mul,
      ENNReal.inv_mul_cancel hp (measure_ne_top μ _)]
  have : NullSingletonClass ν := by
    constructor
    intro x
    simp [ν]
  have he : ∀ x y, cosine ν x y = pair μ (x,y) := by
    have h' (x : ℝ) : color ν x = mark μ x := by
      rw [color,rank,mark,show ν = _ from rfl,measureReal_ennreal_smul_apply,ENNReal.toReal_inv,
        mul_comm,div_eq_mul_inv]
      rfl
    intro x y
    rw [cosine,pair,h',h']
  have hv := exact_third ν (hi.smul_measure (ENNReal.inv_ne_top.mpr hp))
  simp_rw [he] at hv
  unfold ν at hv
  simp only [integral_smul_measure,smul_eq_mul,integral_const_mul] at hv
  have hn : ((μ univ)⁻¹).toReal ≠ 0 := by
    rw [ENNReal.toReal_inv]
    exact inv_ne_zero measureReal_univ_ne_zero
  apply mul_left_cancel₀ (mul_ne_zero hn hn)
  linear_combination hv

end Directions.Rank28
