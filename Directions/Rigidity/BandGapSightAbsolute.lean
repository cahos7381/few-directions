module

public import Directions.Rigidity.BandGapSightBall

/-!
# Absolute continuity converts the narrow-strip estimate into zero linear density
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


theorem finite_angle_density_ae (γ : Measure ℝ) [IsFiniteMeasure γ] :
    ∀ᵐ v ∂volume, FiniteAngleDensity γ v := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv γ volume,
    Measure.rnDeriv_lt_top γ volume] with v hv hn
  obtain ⟨c,hc,hc'⟩ := exists_between hn
  have hp : 0 < c.toReal := ENNReal.toReal_pos ((bot_le.trans_lt hc).ne') hc'.ne
  refine ⟨c.toReal*2,by positivity,?_⟩
  filter_upwards [hv.eventually_lt_const hc,self_mem_nhdsWithin] with r hr hr'
  have he := (ENNReal.div_le_iff_le_mul (Or.inr hc'.ne)
    (Or.inr ((bot_le.trans_lt hc).ne'))).mp hr.le
  rw [Real.volume_closedBall] at he
  have hs := ENNReal.toReal_mono (ENNReal.mul_ne_top hc'.ne ENNReal.ofReal_ne_top) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg (by norm_num)
    (show 0 < r from hr').le),Real.closedBall_eq_Icc,← mul_assoc] at hs
  exact hs

theorem zero_line_of_angles [IsFiniteMeasure μ] [IsFiniteMeasure γ]
    (hac : γ ≪ volume) (h : μ.map (slope p) ≪ γ)
    (hn : ∀ᵐ v ∂μ.map (slope p), NearNegligible μ γ v p)
    (hm : μ.map (slope p) ≠ 0) : ZeroLineDensity μ p := by
  have hd := (h.trans hac).ae_le (finite_angle_density_ae γ)
  obtain ⟨v,_,hv,hv'⟩ := pick_of_ae
    (pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr hm)) (hn.and hd)
  exact zero_line_density hv hv'

end BandGap

end Directions
