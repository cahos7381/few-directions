module

public import Directions.Rigidity.BandGapCompareFlat
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# The required linear lower density is automatic at almost every direction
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


theorem linear_floor_ae (γ : Measure ℝ) [IsFiniteMeasure γ] :
    ∀ᵐ v ∂γ, LinearFloor (window γ v) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv volume γ,
    Measure.rnDeriv_lt_top volume γ] with v hv hn
  obtain ⟨c,hc,hc'⟩ := exists_between hn
  have hp : 0 < c.toReal := ENNReal.toReal_pos ((bot_le.trans_lt hc).ne') hc'.ne
  refine ⟨2/c.toReal,by positivity,?_⟩
  filter_upwards [hv.eventually_lt_const hc,self_mem_nhdsWithin] with r hr hr'
  have he := (ENNReal.div_le_iff_le_mul (Or.inr hc'.ne)
    (Or.inl (measure_ne_top γ _))).mp hr.le
  have hs := ENNReal.toReal_mono (ENNReal.mul_ne_top hc'.ne (measure_ne_top γ _)) he
  rw [Real.volume_closedBall,ENNReal.toReal_ofReal (mul_nonneg (by norm_num)
    (show 0 < r from hr').le),ENNReal.toReal_mul,Real.closedBall_eq_Icc] at hs
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hp).mpr (by rw [mul_comm (window γ v r)]; exact hs)

theorem between_flat_ae [IsFiniteMeasure γ] [NullSingletonClass γ]
    (h : ∀ᵐ v ∂γ, ¬ (BetweenScales γ v).Countable) :
    ∀ᵐ v ∂γ, FlatAngle γ v :=
  between_flat ((linear_floor_ae γ).and h)

end BandGap

end Directions
