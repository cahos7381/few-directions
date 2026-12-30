module

public import Addenda.Limits.BandGapMinimaLevel

/-!
# Finiteness of the true negative logarithmic part, including any diagonal mass
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {p z w : ℂ} {r R A c e : ℝ} {K E S : Set ℂ}


/-- Negative part of the true logarithm, infinite on the diagonal. -/
def negativeLogKernel (p w : ℂ) : ℝ≥0∞ :=
  if w = p then ⊤ else ENNReal.ofReal (-Real.log ‖p-w‖)

def negativeLogMass (μ : Measure ℂ) (p : ℂ) : ℝ≥0∞ :=
  ∫⁻ w, negativeLogKernel p w ∂μ

theorem negative_log_measurable (p : ℂ) : Measurable (negativeLogKernel p) := by
  unfold negativeLogKernel
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    (by fun_prop)

theorem ring_one_eq (p w : ℂ) :
    ringLog p 1 w = max 0 (-Real.log ‖p-w‖) := by
  unfold ringLog
  rcases le_total ‖p-w‖ 1 with h|h
  · rw [max_eq_left h,Real.log_one,zero_sub,
      max_eq_right (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) h))]
  rw [max_eq_right h,sub_self,max_eq_left (neg_nonpos.mpr (Real.log_nonneg h))]

theorem ring_one_nonnegative (p w : ℂ) : 0 ≤ ringLog p 1 w := by
  rw [ring_one_eq]
  exact le_max_left _ _

theorem negative_mass_ring (hp : μ {p} = 0) :
    negativeLogMass μ p = ∫⁻ w, ENNReal.ofReal (ringLog p 1 w) ∂μ := by
  apply lintegral_congr_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hp] with w hw
  simp only [Set.mem_singleton_iff] at hw
  simp [negativeLogKernel,hw,ring_one_eq,ENNReal.ofReal_max]

theorem negative_mass_null (h : negativeLogMass μ p ≠ ⊤) : μ {p} = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ae_lt_top (negative_log_measurable p) h] with w hw hw'
  obtain rfl := Set.mem_singleton_iff.mp hw'
  simp [negativeLogKernel] at hw

theorem regular_negative_finite [IsFiniteMeasure μ] (h : LogRegular μ p) :
    negativeLogMass μ p ≠ ⊤ := by
  rw [negative_mass_ring h.1]
  exact (ring_log_integrable h one_pos).lintegral_lt_top.ne

theorem negative_finite_iff [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) :
    negativeLogMass μ p ≠ ⊤ ↔ LogRegular μ p := by
  refine ⟨fun h => ?_,regular_negative_finite⟩
  have hp := negative_mass_null h
  rw [negative_mass_ring hp] at h
  have hr : Integrable (ringLog p 1) μ := by
    refine ⟨Measurable.aestronglyMeasurable ?_,
      (hasFiniteIntegral_iff_ofReal (ae_of_all μ (ring_one_nonnegative p))).mpr (lt_top_iff_ne_top.mpr h)⟩
    unfold ringLog
    fun_prop
  have he := (compact_max_log hk hμ one_pos p).sub hr
  exact ⟨hp,he.congr (ae_of_all _ fun _ => sub_sub_cancel _ _)⟩

end BandGap

end Directions
