module

public import Addenda.Limits.BandGapTraceLogContinuous

/-!
# Logarithmic integrability away from a small exceptional set and positive capacity of the image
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


theorem principal_log_pieces [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hs : MeasurableSet S)
    (ht : ∀ p ∈ S, ZeroLineDensity μ p ∧
      ∃ c : ℂ, Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c))
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ E ⊆ S, IsCompact E ∧ μ (S \ E) ≤ η ∧ ContinuousOn (traceValue μ) E ∧
      (∀ c : ℂ, IntegrableOn (fun p => Real.log ‖c-traceValue μ p‖) E μ) ∧
      ∃ H : ℝ≥0∞, H ≠ ⊤ ∧ ∀ c : ℂ,
        (∫⁻ p in E, negativeLogKernel c (traceValue μ p) ∂μ) ≤ H := by
  have hf := trace_value_measurable μ
  have hh : S ⊆ traceSites μ (traceValue μ) := by
    intro p hp
    obtain ⟨hd,c,hc⟩ := ht p hp
    exact trace_value_mem hd hc
  obtain ⟨E,he,hc,hb,hl,hu⟩ := trace_compact hf hs hh hη
  obtain ⟨H,hH,hv⟩ := trace_log_global hk hμ hc hf hl hu
  refine ⟨E,he,hc,hb,trace_continuous_on hk hμ hl hu,
    fun c => (trace_law_regular hk hμ hc hf hl hu c).2.comp_measurable hf,
    H,hH,fun c => ?_⟩
  rw [← lintegral_map (negative_log_measurable c) hf]
  exact hv c

theorem principal_image_nonpolar [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hs : MeasurableSet S) (hp : 0 < μ S)
    (ht : ∀ p ∈ S, ZeroLineDensity μ p ∧
      ∃ c : ℂ, Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)) :
    ∃ T : Set ℂ, IsCompact T ∧ ¬ logPolar T ∧
      ∀ c ∈ T, ∃ p ∈ S, Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c) := by
  have hf := trace_value_measurable μ
  have hh : S ⊆ traceSites μ (traceValue μ) := by
    intro p hp
    obtain ⟨hd,c,hc⟩ := ht p hp
    exact trace_value_mem hd hc
  obtain ⟨E,he,hc,hm,hl,hu⟩ := trace_piece hf hs hh hp
  obtain ⟨hi,hq⟩ := trace_image_nonpolar hk hμ hc hm hf hl hu
  refine ⟨_,hi,hq,?_⟩
  rintro c ⟨p,hw,rfl⟩
  obtain ⟨_,c,h⟩ := ht p (he hw)
  exact ⟨p,he hw,by rwa [trace_value_eq h]⟩

end BandGap

end Directions
