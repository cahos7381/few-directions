module

public import Addenda.Limits.BandGapTraceFieldData

/-!
# Entropy transfer requires only Laplacian domination on the observation square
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

variable {u v : ℂ → ℝ} {D L : ℝ} {h : ℂ → ℂ}


theorem field_log_weight [IsFiniteMeasure μ] (he : 0 < ε) (hδ : 0 < δ)
    (hE : MeasurableSet E) (hb : ∀ p ∈ E, ‖p‖ ≤ B) (hr : B + ε ≤ R)
    (hf : Measurable f) (hu : ContDiff ℝ 2 u)
    (hl : ∀ z ∈ Q R, lapCloud μ (s ε E) z ≤ lap u z)
    (ha : ∀ p ∈ E, ∀ z ∈ Metric.ball p ε,
      ‖traceField u z - (f p - c)‖ < δ) :
    2 * diskArea * (∫ p in E, dampedNeg f c δ p ∂μ) ≤
      ∫ z in Q R, neglog (max δ (max |dx u z| |dy u z|)) * lap u z := by
  let w := fun z => neglog (max δ (max |dx u z| |dy u z|))
  have hw : Measurable w := (gradient_log_cont hu hδ).measurable
  have hq (z : ℂ) : ‖w z‖ ≤ neglog δ := by
    rw [Real.norm_eq_abs,abs_of_nonneg (neglog_nonneg _)]
    exact neglog_mono hδ (le_max_left ..)
  have hd (p : ℂ) (hp : p ∈ E) (z : ℂ) (hz : z ∈ Metric.ball p ε) :
      dampedNeg f c δ p ≤ w z := by
    apply neglog_mono (hδ.trans_le (le_max_left ..))
    refine max_le (le_add_of_nonneg_right (norm_nonneg _)) ?_
    exact (trace_field_max u z).trans
      ((norm_le_norm_sub_add _ (f p - c)).trans (add_le_add (ha p hp z hz).le le_rfl))
  refine (weighted_transfer he hE
    (fun _ hp _ hz => (lap_window_inclusion hb hr hp hz).1)
    (damped_neg_integrable μ hf c hδ).integrableOn hw
    (fun _ => neglog_nonneg _) hq hd).trans ?_
  have hi := lap_cloud_integrable μ (variable_continuous ε E).measurable (soft_radius_pos he E)
  apply setIntegral_mono_on (hi.bdd_mul hw.aestronglyMeasurable
    (ae_of_all _ hq)).integrableOn (gradient_log_integrable hu R hδ)
    (entropy_Q_compact R).measurableSet
  exact fun z hz => mul_le_mul_of_nonneg_left (hl z hz) (neglog_nonneg _)

end BandGap

end Directions
