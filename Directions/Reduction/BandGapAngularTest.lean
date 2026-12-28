module

public import Directions.Reduction.BandGapAngularLimit

/-!
# Testing domination of finite measures by continuous functions with values in the unit interval
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

open Wiring Wiring.Sectors

variable {Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {C α : ℝ}
variable {P : Finset ℂ} {p q d : ℂ} {f : ℂ → ℝ} {φ : ℕ → ℕ}

/-- A bounded positive test for domination of two finite measures. -/
def UnitTest (f : ℂ → ℝ) := Continuous f ∧ ∀ d, f d ∈ Set.Icc (0:ℝ) 1

variable {K : Set ℂ}

def outerTest (h : IsClosed K) (n : ℕ) (d : ℂ) : ℝ := h.apprSeq n d

theorem outerTest_unit (h : IsClosed K) (n : ℕ) : UnitTest (outerTest h n) :=
  ⟨NNReal.continuous_coe.comp (h.apprSeq n).continuous,
    fun d => ⟨NNReal.coe_nonneg _, HasOuterApproxClosed.apprSeq_apply_le_one h n d⟩⟩

theorem outerTest_limit (h : IsClosed K) (μ : Measure ℂ) [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ d, outerTest h n d ∂μ) atTop (𝓝 (μ.real K)) := by
  have he : μ.real K = ∫ d, K.indicator (fun _ => (1:ℝ)) d ∂μ := by
    rw [integral_indicator_const _ h.measurableSet, smul_eq_mul, mul_one]
  rw [he]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (outerTest_unit h n).1.aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    refine Eventually.of_forall fun d => ?_
    rw [Real.norm_of_nonneg ((outerTest_unit h n).2 d).1]
    exact ((outerTest_unit h n).2 d).2
  refine Eventually.of_forall fun d => ?_
  have ht := NNReal.tendsto_coe.mpr
    (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq h) d)
  by_cases hd : d ∈ K
  · simpa [outerTest,hd] using ht
  simpa [outerTest,hd] using ht

theorem tests_dominate [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : ℂ → ℝ, UnitTest f → (∫ z, f z ∂μ) ≤ ∫ z, f z ∂ν) : μ ≤ ν := by
  apply Measure.le_iff.mpr
  intro A ha
  by_contra! hA
  obtain ⟨K,hs,hk,ht⟩ := ha.exists_lt_isCompact hA
  have he : μ.real K ≤ ν.real K :=
    le_of_tendsto_of_tendsto (outerTest_limit hk.isClosed μ) (outerTest_limit hk.isClosed ν)
      (Eventually.of_forall fun n => h _ (outerTest_unit hk.isClosed n))
  exact he.not_gt ((ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
    ((measure_mono hs).trans_lt ht))

end BandGap

end Directions
