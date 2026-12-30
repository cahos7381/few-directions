module

public import Addenda.Limits.BandGapTracePolarConnected

/-!
# Polar images under analytic functions of the source and its principal value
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

variable {F : ℂ × ℂ → ℂ} {q : ℂ × ℂ} {n : ℕ}
open scoped ContDiff

variable {φ : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}


theorem jamison_band_trace_polar_proper_null (μ : Measure ℂ) [IsFiniteMeasure μ] (F : ℂ × ℂ → ℂ)
    (hs : MeasurableSet T) (hp : logPolar T) :
    μ (graphSites μ (properTraceImage F T)) = 0 :=
  proper_image_null μ F hs hp

theorem jamison_band_trace_polar_proper_carried (μ : Measure ℂ) [IsFiniteMeasure μ] (F : ℂ × ℂ → ℂ)
    (hs : MeasurableSet T) (hp : logPolar T) :
    LengthCarried (μ.restrict {p | ∃ c : ℂ, (p,c) ∈ properTraceImage F T ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)}) :=
  proper_image_carried μ F hs hp

theorem jamison_band_trace_polar_analytic_null (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hf : AnalyticOnNhd ℂ F U) (hu : IsPreconnected U)
    (hn : ∃ q ∈ U, ∃ u ∈ U, F q ≠ F u)
    (hs : MeasurableSet T) (hp : logPolar T) :
    μ {p | ZeroLineDensity μ p ∧ ∃ c : ℂ, (p,c) ∈ U ∧ F (p,c) ∈ T ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} = 0 :=
  analytic_image_null μ hf hu hn hs hp

theorem jamison_band_trace_polar_analytic_carried (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hf : AnalyticOnNhd ℂ F U) (hu : IsPreconnected U)
    (hn : ∃ q ∈ U, ∃ u ∈ U, F q ≠ F u)
    (hs : MeasurableSet T) (hp : logPolar T) :
    LengthCarried (μ.restrict {p | ∃ c : ℂ, (p,c) ∈ U ∧ F (p,c) ∈ T ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)}) :=
  analytic_image_carried μ hf hu hn hs hp

theorem jamison_band_trace_polar_entire_null (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hf : AnalyticOnNhd ℂ F Set.univ) (hn : ∃ q u, F q ≠ F u)
    (hs : MeasurableSet T) (hp : logPolar T) :
    μ {p | ZeroLineDensity μ p ∧ ∃ c : ℂ, F (p,c) ∈ T ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} = 0 :=
  entire_image_null μ hf hn hs hp

theorem jamison_band_trace_polar_entire_carried (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hf : AnalyticOnNhd ℂ F Set.univ) (hn : ∃ q u, F q ≠ F u)
    (hs : MeasurableSet T) (hp : logPolar T) :
    LengthCarried (μ.restrict {p | ∃ c : ℂ, F (p,c) ∈ T ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)}) :=
  entire_image_carried μ hf hn hs hp


end Directions
