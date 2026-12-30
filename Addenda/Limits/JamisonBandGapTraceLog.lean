module

public import Addenda.Limits.BandGapTraceLogMain

/-!
# Principal values carry positive mass to sets of positive logarithmic capacity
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

theorem jamison_band_trace_log_estimate [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hc : IsCompact E) (hb : ∀ p ∈ E, ‖p‖ ≤ B)
    (hR : 0 < R) (hr : B < R) (hf : Measurable f)
    (hl : uniformLight μ E) (ht : uniformTrace μ E f)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ z, ‖softGradient μ ε E z‖ ≤ M)
    (hM : 0 < M+C) (hd : ‖c‖ ≤ C) (hδ : 0 < δ) :
    2 * diskArea * (∫ p in E, dampedNeg f c δ p ∂μ) ≤ halfBound R (M+C) :=
  trace_log_bound hk hμ hc hb hR hr hf hl ht hm hM hd hδ

theorem jamison_band_trace_log_global [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hc : IsCompact E) (hf : Measurable f)
    (hl : uniformLight μ E) (ht : uniformTrace μ E f) :
    ∃ H : ℝ≥0∞, H ≠ ⊤ ∧ ∀ c : ℂ, negativeLogMass ((μ.restrict E).map f) c ≤ H :=
  trace_log_global hk hμ hc hf hl ht

theorem jamison_band_trace_log_regular [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hc : IsCompact E) (hf : Measurable f)
    (hl : uniformLight μ E) (ht : uniformTrace μ E f) (c : ℂ) :
    LogRegular ((μ.restrict E).map f) c :=
  trace_law_regular hk hμ hc hf hl ht c

theorem jamison_band_trace_log_energy [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hc : IsCompact E) (hf : Measurable f)
    (hl : uniformLight μ E) (ht : uniformTrace μ E f) :
    let ν := (μ.restrict E).map f
    (∫⁻ c, negativeLogMass ν c ∂ν) ≠ ⊤ :=
  trace_law_energy hk hμ hc hf hl ht

theorem jamison_band_trace_log_target [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hf : Measurable f)
    (hs : MeasurableSet S) (hp : 0 < (μ.restrict (traceSites μ f)).map f S) :
    ∃ T ⊆ S, IsCompact T ∧ ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧
      (∀ᵐ w ∂ν, w ∈ T) ∧
      (∃ H : ℝ≥0∞, H ≠ ⊤ ∧ ∀ c : ℂ, negativeLogMass ν c ≤ H) ∧
      (∫⁻ c, negativeLogMass ν c ∂ν) ≠ ⊤ :=
  trace_positive_target hk hμ hf hs hp

theorem jamison_band_trace_log_null [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hs : MeasurableSet S) (hp : logPolar S) :
    μ {p | ZeroLineDensity μ p ∧ ∃ c ∈ S,
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} = 0 :=
  principal_polar_preimage hk hμ hs hp

theorem jamison_band_trace_log_pieces [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hs : MeasurableSet S)
    (ht : ∀ p ∈ S, ZeroLineDensity μ p ∧
      ∃ c : ℂ, Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c))
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ E ⊆ S, IsCompact E ∧ μ (S \ E) ≤ η ∧ ContinuousOn (traceValue μ) E ∧
      (∀ c : ℂ, IntegrableOn (fun p => Real.log ‖c-traceValue μ p‖) E μ) ∧
      ∃ H : ℝ≥0∞, H ≠ ⊤ ∧ ∀ c : ℂ,
        (∫⁻ p in E, negativeLogKernel c (traceValue μ p) ∂μ) ≤ H :=
  principal_log_pieces hk hμ hs ht hη

theorem jamison_band_trace_log_image [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hs : MeasurableSet S) (hp : 0 < μ S)
    (ht : ∀ p ∈ S, ZeroLineDensity μ p ∧
      ∃ c : ℂ, Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)) :
    ∃ T : Set ℂ, IsCompact T ∧ ¬ logPolar T ∧
      ∀ c ∈ T, ∃ p ∈ S, Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c) :=
  principal_image_nonpolar hk hμ hs hp ht

end Directions
