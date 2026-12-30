module

public import Addenda.Limits.BandGapTraceNull

/-!
# Vanishing mass of every Cauchy principal-value level at points of zero linear density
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

theorem jamison_band_trace_compact [IsFiniteMeasure μ] (hf : Measurable f)
    (hs : MeasurableSet S) (ht : S ⊆ traceSites μ f)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ E ⊆ S, IsCompact E ∧ μ (S \ E) ≤ η ∧ uniformLight μ E ∧ uniformTrace μ E f :=
  trace_compact hf hs ht hη

theorem jamison_band_trace_gradient [IsFiniteMeasure μ] (hl : uniformLight μ E)
    (ht : uniformTrace μ E f) (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p ∈ E, ∀ z ∈ closedBall p ε,
      ‖softGradient μ ε E z - f p‖ < δ :=
  trace_gradient_ball hl ht hδ

theorem jamison_band_trace_bound [IsFiniteMeasure μ] (hc : IsClosed E) (hn : E.Nonempty)
    (hl : uniformLight μ E) (ht : uniformTrace μ E f) :
    ∃ M : ℝ, 0 < M ∧ ∀ ε : ℝ, 0 < ε → ∀ z : ℂ, ‖softGradient μ ε E z‖ ≤ M :=
  trace_gradient_bound hc hn hl ht

theorem jamison_band_trace_weighted [IsFiniteMeasure μ] (he : 0 < ε) (hE : MeasurableSet E)
    (hS : ∀ y ∈ E, Metric.ball y ε ⊆ S) (hi : IntegrableOn b E μ)
    (hg : Measurable g) (hn : ∀ z, 0 ≤ g z) (hb : ∀ z, ‖g z‖ ≤ M)
    (h : ∀ y ∈ E, ∀ z ∈ Metric.ball y ε, b y ≤ g z) :
    2 * diskArea * (∫ y in E, b y ∂μ) ≤ ∫ z in S, g z * lapCloud μ (s ε E) z :=
  weighted_transfer he hE hS hi hg hn hb h

theorem jamison_band_trace_sampled [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (c : ℂ) : μ (traceSites μ (fun _ => c)) = 0 :=
  sampled_level_null hk hμ c

theorem jamison_band_trace_principal [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (c : ℂ) :
    μ {p | ZeroLineDensity μ p ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} = 0 :=
  principal_level_null hk hμ c

theorem jamison_band_trace_law [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hf : Measurable f)
    (ht : ∀ᵐ p ∂μ, ZeroLineDensity μ p ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 (f p))) :
    NullSingletonClass (μ.map f) :=
  principal_trace_no_atoms hk hμ hf ht

theorem jamison_band_trace_restriction [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hf : Measurable f) :
    NullSingletonClass ((μ.restrict (traceSites μ f)).map f) :=
  trace_restriction_no_atoms hk hμ hf

end Directions
