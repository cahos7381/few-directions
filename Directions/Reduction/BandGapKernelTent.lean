module

public import Directions.Reduction.BandGapKernelSlack

/-!
# Testing the limit at a single point
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

/-- Tent functions converging to the indicator of one point. -/
def tent (p : ℂ) (n : ℕ) (z : ℂ) : ℝ := max 0 (1 - (n : ℝ) * ‖p-z‖)

theorem tent_cont (p : ℂ) (n : ℕ) : Continuous (tent p n) :=
  continuous_const.max (continuous_const.sub
    (continuous_const.mul (continuous_const.sub continuous_id).norm))

theorem tent_range (p : ℂ) (n : ℕ) (z : ℂ) : 0 ≤ tent p n z ∧ tent p n z ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]

theorem tent_limit [NullSingletonClass μ] (p : ℂ) :
    Tendsto (fun n => ∫ z, tent p n z ∂μ) atTop (𝓝 0) := by
  rw [← integral_zero ℂ ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (tent_cont p n).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (tent_range p n z).1]
    exact (tent_range p n z).2
  filter_upwards [μ.ae_ne p] with z hz
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  have h := (tendsto_natCast_atTop_atTop.atTop_mul_const hd).eventually (eventually_ge_atTop 1)
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [h] with n hn
  exact (max_eq_left (sub_nonpos.mpr hn)).symm

omit [IsProbabilityMeasure μ] in
theorem real_empirical_limit {P : ℕ → Finset ℂ} (hl : EmpiricalLimit P μ)
    (f : ℂ → ℝ) (hf : Continuous f) :
    Tendsto (fun i => (∑ p ∈ P i, f p) / (P i).card) atTop (𝓝 (∫ z, f z ∂μ)) := by
  have h := hl (fun z => (f z : ℂ)) (continuous_ofReal.comp hf)
  have he : (∫ z, (f z : ℂ) ∂μ) = ((∫ z, f z ∂μ : ℝ) : ℂ) := integral_ofReal (𝕜 := ℂ) (f := f)
  rw [he] at h
  have h' := (continuous_re.tendsto _).comp h
  simp only [Function.comp_def, empirical, ← ofReal_sum, ← ofReal_natCast, ← ofReal_div,
    ofReal_re] at h'
  exact h'

end BandGap

end Directions
