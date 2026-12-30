module

public import Addenda.Limits.BandGapTraceFieldGlobal

/-!
# Positive capacity of the image under a principal value plus a subharmonic gradient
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


theorem field_log_pieces [IsFiniteMeasure μ] (hh : positiveTraceField h) (hs : MeasurableSet S)
    (ht : ∀ p ∈ S, ZeroLineDensity μ p ∧
      ∃ c : ℂ, Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c))
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ E ⊆ S, IsCompact E ∧ μ (S \ E) ≤ η ∧ ContinuousOn (fun p => traceValue μ p + h p) E ∧
      (∀ c : ℂ, IntegrableOn (fun p => Real.log ‖c-(traceValue μ p + h p)‖) E μ) ∧
      ∃ H : ℝ≥0∞, H ≠ ⊤ ∧ ∀ c : ℂ,
        (∫⁻ p in E, negativeLogKernel c (traceValue μ p + h p) ∂μ) ≤ H := by
  have hf := trace_value_measurable μ
  have hf' : Measurable (fun p => traceValue μ p + h p) := hf.add hh.1.measurable
  have hw : S ⊆ traceSites μ (traceValue μ) := by
    rw [← trace_domain_eq]
    exact ht
  obtain ⟨E,he,hc,hb,hl,hu⟩ := trace_compact hf hs hw hη
  obtain ⟨H,hH,hv⟩ := field_log_global hc hf hl hu hh
  refine ⟨E,he,hc,hb,(trace_continuous_free hc hl hu).add hh.1.continuousOn,
    fun c => (field_law_regular hc hf hl hu hh c).2.comp_measurable hf',
    H,hH,fun c => ?_⟩
  rw [← lintegral_map (negative_log_measurable c) hf']
  exact hv c

theorem field_image_nonpolar [IsFiniteMeasure μ] (hh : positiveTraceField h)
    (hs : MeasurableSet S) (hp : 0 < μ S)
    (ht : ∀ p ∈ S, ZeroLineDensity μ p ∧
      ∃ c : ℂ, Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)) :
    ∃ T : Set ℂ, IsCompact T ∧ ¬ logPolar T ∧
      ∀ w ∈ T, ∃ p ∈ S, ∃ c : ℂ, Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c) ∧
        c + h p = w := by
  have hf := trace_value_measurable μ
  have hw : S ⊆ traceSites μ (traceValue μ) := by
    rw [← trace_domain_eq]
    exact ht
  obtain ⟨E,he,hc,hm,hl,hu⟩ := trace_piece hf hs hw hp
  let φ := fun p => traceValue μ p + h p
  have hφ : Measurable φ := hf.add hh.1.measurable
  have hi : IsCompact (φ '' E) :=
    hc.image_of_continuousOn ((trace_continuous_free hc hl hu).add hh.1.continuousOn)
  have hv : ∀ᵐ w ∂(μ.restrict E).map φ, w ∈ φ '' E := by
    rw [ae_map_iff (p := fun w => w ∈ φ '' E) hφ.aemeasurable hi.measurableSet]
    exact (ae_restrict_mem hc.measurableSet).mono fun _ h => Set.mem_image_of_mem _ h
  have hq : 0 < (μ.restrict E).map φ Set.univ := by
    rw [Measure.map_apply hφ MeasurableSet.univ,Set.preimage_univ,Measure.restrict_apply_univ]
    exact hm
  obtain ⟨ν,hν,ha,H,hH,hg⟩ := trace_normalize hq hv (field_log_global hc hf hl hu hh)
  refine ⟨φ '' E,hi,fun h => ?_,?_⟩
  · have hq := h _ (Set.Subset.refl _) hi ν hν ha
    have hb := lintegral_mono (μ := ν) (g := fun _ => H) hg
    rw [hq,lintegral_const,measure_univ,mul_one] at hb
    exact hH (top_le_iff.mp hb)
  rintro _ ⟨p,hw,rfl⟩
  exact ⟨p,he hw,_,uniform_trace_tends hu hw,rfl⟩

end BandGap

end Directions
