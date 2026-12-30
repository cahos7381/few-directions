module

public import Addenda.Limits.BandGapTraceLocalCarried

/-!
# Cauchy principal values in a local holomorphic field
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

variable {a : ℂ} {ρ : ℝ}

theorem jamison_band_trace_local_dilation (μ : Measure ℂ) [IsFiniteMeasure μ] (a p : ℂ)
    (hρ : 0 < ρ) (hr : 0 < r) :
    truncatedCauchy (tracePush μ a ρ) (traceZoom a ρ p) r = truncatedCauchy μ p (ρ*r) :=
  trace_push_transform μ a p hρ hr

theorem jamison_band_trace_local_disk (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hh : AnalyticAt ℂ h a) (hs : MeasurableSet T) (hp : logPolar T) :
    ∃ ρ : ℝ, 0 < ρ ∧ μ (Metric.ball a ρ ∩ fieldSites μ h T) = 0 :=
  local_field_null μ hh hs hp

theorem jamison_band_trace_local_polar (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hh : AnalyticOnNhd ℂ h S) (hs : MeasurableSet T) (hp : logPolar T) :
    μ (S ∩ fieldSites μ h T) = 0 :=
  analytic_field_null μ hh hs hp

theorem jamison_band_trace_local_analytic (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hh : AnalyticOnNhd ℂ h S) :
    μ {p ∈ S | ZeroLineDensity μ p ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 (h p))} = 0 :=
  analytic_level_null μ hh

theorem jamison_band_trace_local_open (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hs : IsOpen S) (hh : DifferentiableOn ℂ h S) :
    μ {p ∈ S | ZeroLineDensity μ p ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 (h p))} = 0 :=
  holomorphic_level_null μ hs hh

theorem jamison_band_trace_local_carried (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hh : AnalyticOnNhd ℂ h S) :
    LengthCarried (μ.restrict {p ∈ S |
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 (h p))}) :=
  analytic_level_carried μ hh

theorem jamison_band_trace_local_polar_carried (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hh : AnalyticOnNhd ℂ h S) (hs : MeasurableSet T) (hp : logPolar T) :
    LengthCarried (μ.restrict {p ∈ S | ∃ c : ℂ, c + h p ∈ T ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)}) :=
  analytic_polar_carried μ hh hs hp

end Directions
