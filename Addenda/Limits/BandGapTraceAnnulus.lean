module

public import Addenda.Limits.BandGapTraceData

/-!
# Transfer between adjacent truncations via the linear density in one disk
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric Wolff
open scoped Topology ENNReal

variable {μ : Measure ℂ} {p z w x y c : ℂ} {r t d R M A δ ε : ℝ}
    {K E S T : Set ℂ} {f : ℂ → ℂ}


theorem truncation_change (μ : Measure ℂ) [IsFiniteMeasure μ]
    (p : ℂ) (hr : 0 < r) (ht : r ≤ t) :
    ‖truncatedCauchy μ p r - truncatedCauchy μ p t‖ ≤
      r⁻¹ * μ.real (closedBall p t) := by
  have hs : 0 < t := hr.trans_le ht
  rw [truncatedCauchy,truncatedCauchy,← integral_sub (cut_cauchy_integrable μ p hr)
    (cut_cauchy_integrable μ p hs)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall p t)]
  · apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
    intro w _
    by_cases hw : t ≤ ‖p-w‖
    · simp only [cutCauchy,ite_eq_left hw,ite_eq_left (ht.trans hw),sub_self,norm_zero]
      exact (inv_pos.mpr hr).le
    rw [show cutCauchy p t w = 0 from ite_eq_right hw,sub_zero]
    exact cut_cauchy_bound p w hr
  intro w hw
  rw [mem_closedBall,dist_eq_norm',not_le] at hw
  simp only [cutCauchy,ite_eq_left hw.le,ite_eq_left (ht.trans hw.le),sub_self]

theorem truncation_ratio (μ : Measure ℂ) [IsFiniteMeasure μ]
    (p : ℂ) (hr : 0 < r) (ht : r ≤ t) (hs : t ≤ 2*r) :
    ‖truncatedCauchy μ p r - truncatedCauchy μ p t‖ ≤
      2 * (μ.real (closedBall p t) / t) := by
  have hp : 0 < t := hr.trans_le ht
  refine (truncation_change μ p hr ht).trans ?_
  rw [← div_eq_inv_mul,← mul_div_assoc,div_le_div_iff₀ hr hp]
  exact (mul_le_mul_of_nonneg_left hs measureReal_nonneg).trans_eq (by ring)

theorem truncation_total (μ : Measure ℂ) [IsFiniteMeasure μ]
    (p : ℂ) (hr : 0 < r) :
    ‖truncatedCauchy μ p r‖ ≤ r⁻¹ * μ.real Set.univ := by
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun w => cut_cauchy_bound p w hr)

theorem trace_bounded [IsFiniteMeasure μ] (ht : uniformTrace μ E f) :
    ∃ M : ℝ, 0 < M ∧ ∀ p ∈ E, ‖f p‖ ≤ M := by
  obtain ⟨r,hr,hb⟩ := ht 1 one_pos
  refine ⟨r⁻¹ * μ.real Set.univ + 1,by positivity,fun p hp => ?_⟩
  rw [add_comm]
  refine (norm_le_norm_sub_add (f p) (truncatedCauchy μ p r)).trans
    (add_le_add ?_ (truncation_total μ p hr))
  rw [norm_sub_rev]
  exact (hb p hp r hr le_rfl).le

end BandGap

end Directions
