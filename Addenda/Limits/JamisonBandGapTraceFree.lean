module

public import Addenda.Limits.BandGapTraceFreeLaw

/-!
# Cauchy principal values of arbitrary finite measures at points of zero linear density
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

theorem jamison_band_trace_free_iff [IsFiniteMeasure μ] :
    p ∈ traceSites μ f ↔ ZeroLineDensity μ p ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 (f p)) :=
  trace_iff_principal

theorem jamison_band_trace_free_domain (μ : Measure ℂ) [IsFiniteMeasure μ] :
    MeasurableSet {p | ZeroLineDensity μ p ∧
      ∃ c : ℂ, Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} :=
  trace_domain_measurable μ

theorem jamison_band_trace_free_target_measurable (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hs : MeasurableSet T) : MeasurableSet {p | ZeroLineDensity μ p ∧ ∃ c ∈ T,
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} :=
  principal_target_measurable μ hs

theorem jamison_band_trace_free_estimate [IsFiniteMeasure μ] (hc : IsCompact E) (hf : Measurable f)
    (hl : uniformLight μ E) (ht : uniformTrace μ E f) :
    ∃ H : ℝ≥0∞, H ≠ ⊤ ∧ ∀ c : ℂ, negativeLogMass ((μ.restrict E).map f) c ≤ H :=
  trace_log_global_free hc hf hl ht

theorem jamison_band_trace_free_pieces [IsFiniteMeasure μ] (hs : MeasurableSet S)
    (ht : ∀ p ∈ S, ZeroLineDensity μ p ∧
      ∃ c : ℂ, Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c))
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ E ⊆ S, IsCompact E ∧ μ (S \ E) ≤ η ∧ ContinuousOn (traceValue μ) E ∧
      (∀ c : ℂ, IntegrableOn (fun p => Real.log ‖c-traceValue μ p‖) E μ) ∧
      ∃ H : ℝ≥0∞, H ≠ ⊤ ∧ ∀ c : ℂ,
        (∫⁻ p in E, negativeLogKernel c (traceValue μ p) ∂μ) ≤ H :=
  principal_log_pieces_free hs ht hη

theorem jamison_band_trace_free_image [IsFiniteMeasure μ] (hs : MeasurableSet S) (hp : 0 < μ S)
    (ht : ∀ p ∈ S, ZeroLineDensity μ p ∧
      ∃ c : ℂ, Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)) :
    ∃ T : Set ℂ, IsCompact T ∧ ¬ logPolar T ∧
      ∀ c ∈ T, ∃ p ∈ S, Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c) :=
  principal_image_nonpolar_free hs hp ht

theorem jamison_band_trace_free_null (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hs : MeasurableSet T) (hp : logPolar T) :
    μ {p | ZeroLineDensity μ p ∧ ∃ c ∈ T,
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} = 0 :=
  principal_polar_preimage_free μ hs hp

theorem jamison_band_trace_free_level (μ : Measure ℂ) [IsFiniteMeasure μ] (c : ℂ) :
    μ {p | ZeroLineDensity μ p ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} = 0 :=
  principal_level_null_free μ c

theorem jamison_band_trace_free_target [IsFiniteMeasure μ] (hf : Measurable f)
    (hs : MeasurableSet S) (hp : 0 < (μ.restrict (traceSites μ f)).map f S) :
    ∃ T ⊆ S, IsCompact T ∧ ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧
      (∀ᵐ w ∂ν, w ∈ T) ∧
      (∃ H : ℝ≥0∞, H ≠ ⊤ ∧ ∀ c : ℂ, negativeLogMass ν c ≤ H) ∧
      (∫⁻ c, negativeLogMass ν c ∂ν) ≠ ⊤ :=
  trace_positive_target_free hf hs hp

theorem jamison_band_trace_free_polar [IsFiniteMeasure μ] (hf : Measurable f)
    (hs : MeasurableSet S) (hp : logPolar S) :
    (μ.restrict (traceSites μ f)).map f S = 0 :=
  trace_polar_null_free hf hs hp

theorem jamison_band_trace_free_law (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hf : Measurable f) : NullSingletonClass ((μ.restrict (traceSites μ f)).map f) :=
  trace_restriction_no_atoms_free μ hf

end Directions
