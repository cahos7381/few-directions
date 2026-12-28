module

public import Directions.Rigidity.BandGapJensenPoint

/-!
# A logarithmic majorant controls absolute circle integrals without bounded support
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


open scoped Real
open Mantle


def turnCap (z : ℂ) (r : ℝ) (w : ℂ) :=
  Real.log 2 + |Real.log (max r ‖z-w‖)|

theorem turn_cap_integrable [IsFiniteMeasure μ] (h : LogRegular μ z) (hr : 0 < r) :
    Integrable (turnCap z r) μ := by
  exact (integrable_const _).add (log_max_integrable h hr).abs

theorem turn_log_cap (z w : ℂ) (hr : 0 < r) (θ : ℝ) :
    turnLog z r θ w ≤ turnCap z r w := by
  let d := max r ‖z-w‖
  have hd : 0 < d := hr.trans_le (le_max_left _ _)
  have hu : ‖circleMap z r θ - w‖ ≤ 2 * d := by
    have h := norm_circleMap_sub_le z r θ w
    rw [dist_eq_norm,abs_of_pos hr] at h
    have h₁ : r ≤ d := le_max_left _ _
    have h₂ : ‖z-w‖ ≤ d := le_max_right _ _
    linarith
  unfold turnLog turnCap
  rcases (norm_nonneg (circleMap z r θ - w)).eq_or_lt with h₀|h₀
  · rw [← h₀, Real.log_zero]
    exact add_nonneg (Real.log_nonneg (by norm_num)) (abs_nonneg _)
  have hh := Real.log_le_log h₀ hu
  rw [Real.log_mul (by norm_num) hd.ne'] at hh
  exact hh.trans (add_le_add le_rfl (le_abs_self _))

theorem turn_log_norm (z w : ℂ) (hr : 0 < r) :
    (∫ θ, ‖turnLog z r θ w‖ ∂Mantle.turn) ≤
      (2*π) * (2 * turnCap z r w) - (2*π)*Real.log (max r ‖z-w‖) := by
  have hi := turn_log_integrable z w r
  have hl (θ : ℝ) : ‖turnLog z r θ w‖ ≤ 2 * turnCap z r w - turnLog z r θ w := by
    have hc := turn_log_cap z w hr θ
    have hn : 0 ≤ turnCap z r w :=
      add_nonneg (Real.log_nonneg (by norm_num)) (abs_nonneg _)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  have hb := integral_mono hi.norm ((integrable_const _).sub hi) hl
  simp only [Pi.sub_apply] at hb
  rw [integral_sub (integrable_const _) hi,integral_const,turn_real,smul_eq_mul,
    turn_log_integral z w hr] at hb
  exact hb

end BandGap

end Directions
