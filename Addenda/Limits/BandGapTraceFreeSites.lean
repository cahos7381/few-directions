module

public import Addenda.Limits.BandGapTraceLogMain

/-!
# Discrete probes characterize the ordinary principal value at points of zero linear density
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


theorem light_implies_zero (hl : uniformLight μ E) (hp : p ∈ E) :
    ZeroLineDensity μ p := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hR,h⟩ := hl (ε/2) (by positivity)
  filter_upwards [Ioc_mem_nhdsGT hR] with r hr
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (div_nonneg measureReal_nonneg hr.1.le)]
  exact ((div_le_iff₀ hr.1).mpr (h p hp r hr.1 hr.2)).trans_lt (half_lt_self hε)

theorem uniform_trace_tends (ht : uniformTrace μ E f) (hp : p ∈ E) :
    Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 (f p)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hR,h⟩ := ht ε hε
  filter_upwards [Ioc_mem_nhdsGT hR] with r hr
  rw [dist_eq_norm]
  exact h p hp r hr.1 hr.2

theorem trace_iff_principal [IsFiniteMeasure μ] :
    p ∈ traceSites μ f ↔ ZeroLineDensity μ p ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 (f p)) := by
  refine ⟨fun hp => ?_,fun h => mem_trace h.1 h.2⟩
  have he : TendstoUniformlyOn (traceError μ f) (fun _ => 0) atTop {p} :=
    tendstoUniformlyOn_singleton_iff_tendsto.mpr (trace_error_tends hp)
  obtain ⟨hl,ht⟩ := trace_error_control he
  exact ⟨light_implies_zero hl rfl,uniform_trace_tends ht rfl⟩

theorem trace_domain_eq (μ : Measure ℂ) [IsFiniteMeasure μ] :
    {p | ZeroLineDensity μ p ∧
      ∃ c : ℂ, Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} =
      traceSites μ (traceValue μ) := by
  ext p
  constructor
  · rintro ⟨hd,c,hc⟩
    exact trace_value_mem hd hc
  intro h
  obtain ⟨hd,ht⟩ := trace_iff_principal.mp h
  exact ⟨hd,_,ht⟩

theorem trace_domain_measurable (μ : Measure ℂ) [IsFiniteMeasure μ] :
    MeasurableSet {p | ZeroLineDensity μ p ∧
      ∃ c : ℂ, Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} := by
  rw [trace_domain_eq]
  exact trace_measurable μ (trace_value_measurable μ)

end BandGap

end Directions
