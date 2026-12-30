module

public import Addenda.Limits.BandGapTraceFieldHolomorphic

/-!
# Principal values cannot agree with a prescribed entire function on a set of positive mass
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


theorem field_target_measurable (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hh : Measurable h) (hs : MeasurableSet T) :
    MeasurableSet {p | ZeroLineDensity μ p ∧ ∃ c : ℂ, c + h p ∈ T ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} := by
  have he : {p | ZeroLineDensity μ p ∧ ∃ c : ℂ, c + h p ∈ T ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} =
      (traceValue μ + h) ⁻¹' T ∩ traceSites μ (traceValue μ) := by
    ext p
    constructor
    · rintro ⟨hd,c,hc,ht⟩
      exact ⟨show traceValue μ p + h p ∈ T by rwa [trace_value_eq ht],trace_value_mem hd ht⟩
    rintro ⟨hc,ht⟩
    obtain ⟨hd,hu⟩ := trace_iff_principal.mp ht
    exact ⟨hd,_,hc,hu⟩
  rw [he]
  exact ((trace_value_measurable μ).add hh hs).inter (trace_measurable μ (trace_value_measurable μ))

theorem field_polar_null (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hh : positiveTraceField h) (hs : MeasurableSet T) (hp : logPolar T) :
    μ {p | ZeroLineDensity μ p ∧ ∃ c : ℂ, c + h p ∈ T ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} = 0 := by
  by_contra hq
  have hw : ∀ p ∈ {p | ZeroLineDensity μ p ∧ ∃ c : ℂ, c + h p ∈ T ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)}, ZeroLineDensity μ p ∧
      ∃ c : ℂ, Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c) := by
    rintro p ⟨hd,c,_,ht⟩
    exact ⟨hd,c,ht⟩
  obtain ⟨L,_,hn,hv⟩ := field_image_nonpolar hh
    (field_target_measurable μ hh.1.measurable hs) (pos_iff_ne_zero.mpr hq) hw
  have he : L ⊆ T := by
    intro w hw
    obtain ⟨p,⟨_,d,hd,hu⟩,c,ht,rfl⟩ := hv w hw
    rwa [tendsto_nhds_unique ht hu]
  exact hn (fun K hk => hp K (hk.trans he))

theorem field_level_null (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hh : positiveTraceField h) (c : ℂ) :
    μ {p | ZeroLineDensity μ p ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 (c - h p))} = 0 := by
  refine measure_mono_null ?_
    (field_polar_null μ hh (measurableSet_singleton c) (log_polar_singleton c))
  intro p hp
  exact ⟨hp.1,c - h p,sub_add_cancel c (h p),hp.2⟩

theorem entire_level_null (μ : Measure ℂ) [IsFiniteMeasure μ] (hh : Differentiable ℂ h) :
    μ {p | ZeroLineDensity μ p ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 (h p))} = 0 := by
  simpa only [Pi.neg_apply,sub_neg_eq_add,zero_add] using
    field_level_null μ (holomorphic_positive_field hh.neg) 0

end BandGap

end Directions
