module

public import Addenda.Limits.BandGapTraceLogKernel

/-!
# The entropy bound on the plane controls the integral on the source measure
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

variable {b g : ℂ → ℝ} {B : ℝ}

variable {C H : ℝ}


theorem trace_log_weight [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (he : 0 < ε) (hδ : 0 < δ)
    (hE : MeasurableSet E) (hb : ∀ p ∈ E, ‖p‖ ≤ B) (hr : B + ε ≤ R)
    (hf : Measurable f) (ha : ∀ p ∈ E, ∀ z ∈ closedBall p ε,
      ‖softGradient μ ε E z - f p‖ < δ) (c : ℂ) :
    let u := tracePotential μ ε E c
    2 * diskArea * (∫ p in E, dampedNeg f c δ p ∂μ) ≤
      ∫ z in Q R, neglog (max δ (max |dx u z| |dy u z|)) * lap u z := by
  intro u
  have hu : ContDiff ℝ 2 u := trace_potential_smooth hk hμ he E c
  have hΔ : lap u = lapCloud μ (s ε E) :=
    (trace_potential_lap hk hμ he E c).trans
      (soft_lap_function hk hμ (variable_continuous ε E) (soft_radius_pos he E))
  rw [hΔ]
  apply weighted_transfer (M := neglog δ) he hE
    (fun _ hp _ hz => (lap_window_inclusion hb hr hp hz).1)
    (damped_neg_integrable μ hf c hδ).integrableOn
    (gradient_log_cont hu hδ).measurable (fun _ => neglog_nonneg _)
  · intro z
    rw [Real.norm_eq_abs,abs_of_nonneg (neglog_nonneg _)]
    exact neglog_mono hδ (le_max_left ..)
  intro p hp z hz
  exact trace_log_point hk hμ he hδ (ha p hp z (Metric.ball_subset_closedBall hz)) c

theorem trace_log_bound [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hc : IsCompact E) (hb : ∀ p ∈ E, ‖p‖ ≤ B)
    (hR : 0 < R) (hr : B < R) (hf : Measurable f)
    (hl : uniformLight μ E) (ht : uniformTrace μ E f)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ z, ‖softGradient μ ε E z‖ ≤ M)
    (hM : 0 < M+C) (hd : ‖c‖ ≤ C) (hδ : 0 < δ) :
    2 * diskArea * (∫ p in E, dampedNeg f c δ p ∂μ) ≤ halfBound R (M+C) := by
  obtain ⟨ε,he,ha⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Set.Ioc 0 (R-B)
    from Ioc_mem_nhdsGT (sub_pos.mpr hr)).and (trace_gradient_ball hl ht hδ)).exists
  have hu := trace_potential_smooth hk hμ he.1 E c
  have hv := trace_bound_box hk hμ he.1 (hm ε he.1) hd
  refine (trace_log_weight hk hμ he.1 hδ hc.measurableSet hb
    (by linarith only [he.2] : B + ε ≤ R) hf ha c).trans ?_
  exact weak_entropy hu hR hM (fun z _ => (hv z).1) (fun z _ => (hv z).2)
    (fun z _ => trace_potential_positive hk hμ he.1 E c z) hδ

end BandGap

end Directions
