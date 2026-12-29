module

public import Directions.Arithmetic.Arithmetic28Chebyshev
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Existence of the additive Mertens constant in Mangoldt form

Abel summation reduces convergence to integrability of the first remainder
against the derivative of the reciprocal logarithm.
-/

@[expose] public section

noncomputable section

open Finset Filter Real MeasureTheory
open ArithmeticFunction hiding log id
open scoped Topology Classical

namespace Directions.Arithmetic.Mertens

def firstRemainder (t : ℝ) : ℝ :=
  (mass t - log t) * (t⁻¹ / log t ^ 2)

/-- This representation determines the constant before identifying it with γ. -/
def offset : ℝ := 1 - log (log 2) + ∫ t in Set.Ioi (2 : ℝ), firstRemainder t

lemma measurable_partial (f : ℕ → ℝ) :
    Measurable (fun x : ℝ => ∑ d ∈ Icc 0 ⌊x⌋₊, f d) :=
  (measurable_of_countable (fun n : ℕ => ∑ d ∈ Icc 0 n, f d)).comp Nat.measurable_floor

private lemma residual_integrable : IntegrableOn firstRemainder (Set.Ioi 2) := by
  have hh := (integrableOn_inv_div_log_sq_Ioi (show (1:ℝ)<2 by norm_num)).const_mul 12
  refine hh.mono' ?_ ?_
  · have hm : Measurable mass := measurable_partial weight
    unfold firstRemainder
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (2:ℝ)))] with t ht
    have ht' : (2:ℝ)<t := ht
    have hn : 0 ≤ t⁻¹ / log t ^ 2 := by
      have : 0 < t := by linarith
      positivity
    rw [Real.norm_eq_abs, firstRemainder, abs_mul, abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_right (mass_error (by linarith)) hn

private lemma mass_asymptotic :
    Tendsto (fun t : ℝ => mass t / log t) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ ((tendsto_const_nhds (x := (12:ℝ))).div_atTop tendsto_log_atTop)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have hp := log_pos ht
  rw [Real.norm_eq_abs, div_sub_one hp.ne', abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right (mass_error ht.le) hp.le

private lemma finite_abel {x : ℝ} (hx : 2 ≤ x) :
    total x - log (log x) = mass x / log x - log (log 2) + ∫ t in (2:ℝ)..x, firstRemainder t := by
  have hd : ∀ t ∈ Set.Icc 2 x, DifferentiableAt ℝ (fun t => (log t)⁻¹) t := by
    intro t ht
    exact (hasDerivAt_inv_log (by linarith [ht.1] : t ≠ 0)
      (by linarith [ht.1]) (by linarith [ht.1])).differentiableAt
  have hi : IntegrableOn (deriv (fun t => (log t)⁻¹)) (Set.Icc 2 x) := by
    rw [deriv_inv_log]
    refine ContinuousOn.integrableOn_Icc fun t ht => ContinuousAt.continuousWithinAt ?_
    have ht' : 1 < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hl := (log_pos ht').ne'
    fun_prop (disch := positivity)
  have h₀ := sum_mul_eq_sub_integral_mul₁ weight weight_zero weight_one x hd hi
  change total x = (log x)⁻¹ * mass x -
    ∫ t in Set.Ioc (2:ℝ) x, deriv (fun t => (log t)⁻¹) t * mass t at h₀
  have he : (∫ t in Set.Ioc (2:ℝ) x, deriv (fun t => (log t)⁻¹) t * mass t) =
      -((∫ t in Set.Ioc (2:ℝ) x, firstRemainder t) + (log (log x) - log (log 2))) := by
    have hi' : IntegrableOn (fun t : ℝ => t⁻¹ / log t) (Set.Icc 2 x) := by
      refine ContinuousOn.integrableOn_Icc fun t ht => ContinuousAt.continuousWithinAt ?_
      have ht' : 1 < t := by linarith [ht.1]
      have ht0 : t ≠ 0 := by linarith
      have hl := (log_pos ht').ne'
      fun_prop (disch := positivity)
    rw [← integral_inv_div_log (by norm_num) (by linarith), intervalIntegral.integral_of_le hx,
      ← integral_add (residual_integrable.mono_set Set.Ioc_subset_Ioi_self)
        (hi'.mono_set Set.Ioc_subset_Icc_self), ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have hl := (log_pos (show 1<t by linarith [ht.1])).ne'
    rw [deriv_inv_log_apply, firstRemainder]
    field_simp
    ring
  rw [h₀, he, intervalIntegral.integral_of_le hx, div_eq_mul_inv]
  ring

theorem total_limit : Tendsto (fun x => total x - log (log x)) atTop (𝓝 offset) := by
  have hi := intervalIntegral_tendsto_integral_Ioi 2 residual_integrable
    (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)
  exact ((mass_asymptotic.sub_const (log (log 2))).add hi).congr'
    ((eventually_ge_atTop (2:ℝ)).mono fun _ hx => (finite_abel hx).symm)

end Directions.Arithmetic.Mertens
