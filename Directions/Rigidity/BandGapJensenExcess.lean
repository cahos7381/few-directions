module

public import Directions.Rigidity.BandGapJensenRatio

/-!
# Radial Jensen excess stays positive and inherits small-ball domination
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν ξ ω η : Measure ℂ} {z w v : ℂ} {D t : ℝ≥0∞}
variable {r s R a u B C : ℝ} {S T : Set ℂ}


theorem disk_excess_positive (hz : z ∈ live ω) (hr : 0 < r) :
    0 < diskExcess ω z r := by
  have hn : 0 < ω (closedBall z (r * Real.exp (-1))) :=
    (hz _ (by positivity)).trans_le (measure_mono ball_subset_closedBall)
  calc
    0 < ω (closedBall z (r * Real.exp (-1))) := hn
    _ = ∫⁻ _t in Set.Ioc (0 : ℝ) 1, ω (closedBall z (r * Real.exp (-1))) := by
      rw [setLIntegral_const,Real.volume_Ioc,sub_zero,ENNReal.ofReal_one,mul_one]
    _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, ω (closedBall z (r * Real.exp (-t))) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact measure_mono (closedBall_subset_closedBall (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg ht.2)) hr.le))
    _ ≤ diskExcess ω z r := lintegral_mono_set Set.Ioc_subset_Ioi_self

theorem disk_excess_compare (hD : D ≠ ⊤)
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0, D * η (closedBall z r) ≤ ω (closedBall z r)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, D * diskExcess η z r ≤ diskExcess ω z r := by
  obtain ⟨u,hu,hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  filter_upwards [Ioc_mem_nhdsGT hu] with r hr
  unfold diskExcess
  rw [← lintegral_const_mul' _ _ hD]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
  have hr' : 0 < r := hr.1
  exact hb ⟨mul_pos hr' (Real.exp_pos _),
    (mul_le_of_le_one_right hr'.le ht').trans hr.2⟩

end BandGap

end Directions
