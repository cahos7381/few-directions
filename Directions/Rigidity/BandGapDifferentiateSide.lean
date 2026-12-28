module

public import Directions.Rigidity.BandGapSightAbsolute

/-!
# Differentiation on both sides with the common symmetric denominator
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {γ : Measure ℝ} {v w r s t u β c : ℝ}

variable {μ ρ σ : Measure ℂ} {p q z : ℂ} {x y l h : ℝ}

variable {ν : Measure ℝ} {k : ℝ → ENNReal} {f : ℝ → ℝ} {I : XInterval}


theorem half_subset_ball (v : ℝ) (i : Bool) (hr : 0 < r) :
    halfInterval v i r ⊆ Metric.closedBall v r := by
  rw [Real.closedBall_eq_Icc]
  cases i <;> simp only [halfInterval,Bool.false_eq_true,ite_false,ite_true] <;>
    exact Set.Icc_subset_Icc (by linarith) (by linarith)

theorem side_error_integral [IsFiniteMeasure γ] (hf : Integrable f γ)
    (v : ℝ) (i : Bool) (hr : 0 < r) :
    ‖((∫ x in halfInterval v i r, f x ∂γ) - f v * side γ v i r) / window γ v r‖ ≤
      ⨍ x in Metric.closedBall v r, ‖f x - f v‖ ∂γ := by
  have he : (∫ x in halfInterval v i r, f x ∂γ) - f v * side γ v i r =
      ∫ x in halfInterval v i r, f x - f v ∂γ := by
    rw [integral_sub hf.integrableOn (integrable_const _),setIntegral_const,
      smul_eq_mul,side_eq,mul_comm]
  rw [he,norm_div,Real.norm_of_nonneg (show 0 ≤ window γ v r from measureReal_nonneg),
    setAverage_eq,smul_eq_mul,div_eq_inv_mul,window,← Real.closedBall_eq_Icc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr measureReal_nonneg)
  refine (norm_integral_le_integral_norm _).trans ?_
  exact setIntegral_mono_set (hf.sub (integrable_const (f v))).norm.integrableOn
    (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ hx => half_subset_ball v i hr hx)

theorem integral_side_density [IsFiniteMeasure γ] (hf : Integrable f γ) :
    ∀ᵐ v ∂γ, SideDensity γ v
      (fun i r => ∫ x in halfInterval v i r, f x ∂γ) (f v) := by
  have hh := (Besicovitch.vitaliFamily γ).ae_tendsto_average_norm_sub hf.locallyIntegrable
  filter_upwards [hh] with v hv
  intro i
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (hv.comp (Besicovitch.tendsto_filterAt γ v))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact side_error_integral hf v i hr

end BandGap

end Directions
