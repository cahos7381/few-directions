module

public import Addenda.Limits.BandGapTraceFieldNull

/-!
# Strong Cauchy principal-value rigidity in an external subharmonic field
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

open BandGap

open MeasureTheory Filter Metric Wolff
open scoped Topology ENNReal

variable {μ : Measure ℂ} {p z w x y c : ℂ} {r t d R M A δ ε : ℝ}
    {K E S T : Set ℂ} {f : ℂ → ℂ}

variable {b g : ℂ → ℝ} {B : ℝ}

variable {C H : ℝ}

variable {u v : ℂ → ℝ} {D L : ℝ} {h : ℂ → ℂ}

theorem jamison_band_trace_field_smooth (hu : ContDiff ℝ 2 u) (hl : ∀ z, 0 ≤ lap u z) :
    positiveTraceField (traceField u) :=
  positive_trace_field hu hl

theorem jamison_band_trace_field_holomorphic (hh : Differentiable ℂ h) : positiveTraceField h :=
  holomorphic_positive_field hh

theorem jamison_band_trace_field_estimate [IsFiniteMeasure μ] (hc : IsCompact E) (hf : Measurable f)
    (hl : uniformLight μ E) (ht : uniformTrace μ E f) (hh : positiveTraceField h) :
    ∃ H : ℝ≥0∞, H ≠ ⊤ ∧ ∀ c : ℂ,
      negativeLogMass ((μ.restrict E).map (fun p => f p + h p)) c ≤ H :=
  field_log_global hc hf hl ht hh

theorem jamison_band_trace_field_pieces [IsFiniteMeasure μ] (hh : positiveTraceField h) (hs : MeasurableSet S)
    (ht : ∀ p ∈ S, ZeroLineDensity μ p ∧
      ∃ c : ℂ, Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c))
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ E ⊆ S, IsCompact E ∧ μ (S \ E) ≤ η ∧ ContinuousOn (fun p => traceValue μ p + h p) E ∧
      (∀ c : ℂ, IntegrableOn (fun p => Real.log ‖c-(traceValue μ p + h p)‖) E μ) ∧
      ∃ H : ℝ≥0∞, H ≠ ⊤ ∧ ∀ c : ℂ,
        (∫⁻ p in E, negativeLogKernel c (traceValue μ p + h p) ∂μ) ≤ H :=
  field_log_pieces hh hs ht hη

theorem jamison_band_trace_field_image [IsFiniteMeasure μ] (hh : positiveTraceField h)
    (hs : MeasurableSet S) (hp : 0 < μ S)
    (ht : ∀ p ∈ S, ZeroLineDensity μ p ∧
      ∃ c : ℂ, Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)) :
    ∃ T : Set ℂ, IsCompact T ∧ ¬ logPolar T ∧
      ∀ w ∈ T, ∃ p ∈ S, ∃ c : ℂ, Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c) ∧
        c + h p = w :=
  field_image_nonpolar hh hs hp ht

theorem jamison_band_trace_field_null (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hh : positiveTraceField h) (hs : MeasurableSet T) (hp : logPolar T) :
    μ {p | ZeroLineDensity μ p ∧ ∃ c : ℂ, c + h p ∈ T ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} = 0 :=
  field_polar_null μ hh hs hp

theorem jamison_band_trace_field_level (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hh : positiveTraceField h) (c : ℂ) :
    μ {p | ZeroLineDensity μ p ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 (c - h p))} = 0 :=
  field_level_null μ hh c

theorem jamison_band_trace_field_entire (μ : Measure ℂ) [IsFiniteMeasure μ] (hh : Differentiable ℂ h) :
    μ {p | ZeroLineDensity μ p ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 (h p))} = 0 :=
  entire_level_null μ hh

end Directions
