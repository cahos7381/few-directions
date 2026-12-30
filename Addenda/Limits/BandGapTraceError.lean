module

public import Addenda.Limits.BandGapTraceAnnulus

/-!
# One scalar error controls density decay and the trace at every radius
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


def traceError (μ : Measure ℂ) (f : ℂ → ℂ) (n : ℕ) (p : ℂ) : ℝ :=
  ratio μ n p + ‖sampledCauchy μ n p - f p‖

theorem trace_error_measurable (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hf : Measurable f) (n : ℕ) : Measurable (traceError μ f n) := by
  exact (ratio_measurable μ n).add (((sampled_measurable μ n).sub hf).norm)

theorem trace_error_tends (hp : p ∈ traceSites μ f) :
    Tendsto (fun n => traceError μ f n p) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => ratio μ n p) atTop (𝓝 0) := hp.1
  have hu : Tendsto (fun n => sampledCauchy μ n p) atTop (𝓝 (f p)) := hp.2
  simpa only [add_zero,traceError] using hd.add (tendsto_iff_norm_sub_tendsto_zero.mp hu)

theorem trace_error_small
    (ht : TendstoUniformlyOn (traceError μ f) (fun _ => 0) atTop E)
    (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ k ≥ n, ∀ p ∈ E, traceError μ f k p < δ := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp ht δ hδ)
  refine ⟨n,fun k hk p hp => ?_⟩
  have he := hn k hk p hp
  rw [dist_zero_left,Real.norm_eq_abs] at he
  exact (le_abs_self _).trans_lt he

theorem trace_error_control [IsFiniteMeasure μ]
    (ht : TendstoUniformlyOn (traceError μ f) (fun _ => 0) atTop E) :
    uniformLight μ E ∧ uniformTrace μ E f := by
  constructor
  · apply uniform_of_ticks
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨n,hn⟩ := trace_error_small ht hε
    filter_upwards [eventually_ge_atTop n] with k hk p hp
    have hq : 0 ≤ ratio μ k p := div_nonneg measureReal_nonneg (tick_pos k).le
    rw [dist_zero_left,Real.norm_eq_abs,abs_of_nonneg hq]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans_lt (hn k hk p hp)
  intro δ hδ
  obtain ⟨n,hn⟩ := trace_error_small ht (show 0 < δ / 2 by positivity)
  refine ⟨tick n,tick_pos n,fun p hp r hr hr' => ?_⟩
  obtain ⟨k,hk,h₁,h₂⟩ := tick_cover hr hr'
  have he := truncation_ratio μ p hr h₁ h₂
  change ‖truncatedCauchy μ p r - sampledCauchy μ k p‖ ≤ 2 * ratio μ k p at he
  have hu := hn k hk p hp
  unfold traceError at hu
  have hh := dist_triangle (truncatedCauchy μ p r) (sampledCauchy μ k p) (f p)
  simp only [dist_eq_norm] at hh
  refine hh.trans_lt ?_
  linarith only [hu,he,norm_nonneg (sampledCauchy μ k p - f p)]

end BandGap

end Directions
