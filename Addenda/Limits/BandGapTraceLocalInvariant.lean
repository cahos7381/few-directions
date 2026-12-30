module

public import Addenda.Limits.BandGapTraceLocalDilation

/-!
# Principal values and zero density are invariant under simultaneous rescaling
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

variable {a : ℂ} {ρ : ℝ}


theorem trace_zoom_kernel (a p w : ℂ) (hρ : 0 < ρ) (r : ℝ) :
    cutCauchy (traceZoom a ρ p) r (traceZoom a ρ w) =
      (ρ:ℂ) * cutCauchy p (ρ*r) w := by
  unfold cutCauchy
  simp only [trace_zoom_norm a p w hρ,le_div_iff₀ hρ,mul_comm r ρ]
  split
  · rw [traceZoom,traceZoom,← sub_div,sub_sub_sub_cancel_right,inv_div,div_eq_mul_inv]
  rw [mul_zero]

theorem trace_push_transform (μ : Measure ℂ) [IsFiniteMeasure μ] (a p : ℂ)
    (hρ : 0 < ρ) (hr : 0 < r) :
    truncatedCauchy (tracePush μ a ρ) (traceZoom a ρ p) r = truncatedCauchy μ p (ρ*r) := by
  have hi := cut_cauchy_integrable (μ.map (traceZoom a ρ)) (traceZoom a ρ p) hr
  have hn : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  unfold truncatedCauchy tracePush
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    integral_map (trace_zoom_cont a ρ).measurable.aemeasurable hi.aestronglyMeasurable]
  simp_rw [fun w => trace_zoom_kernel a p w hρ r]
  rw [integral_const_mul,Complex.real_smul,Complex.ofReal_inv,inv_mul_cancel_left₀ hn]

theorem trace_zoom_tends (hρ : 0 < ρ) :
    Tendsto (fun r : ℝ => ρ*r) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,eventually_mem_nhdsWithin.mono fun r hr => mul_pos hρ hr⟩
  simpa only [mul_zero,id_eq] using
    (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (tendsto_id (α := ℝ) (x := 𝓝 0))).const_mul ρ

theorem trace_push_density (a : ℂ) (hρ : 0 < ρ) (hd : ZeroLineDensity μ p) :
    ZeroLineDensity (tracePush μ a ρ) (traceZoom a ρ p) := by
  refine (hd.comp (trace_zoom_tends hρ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  simp only [Function.comp_apply,trace_push_mass μ a p hρ,div_eq_mul_inv,mul_inv_rev]
  ring

theorem trace_push_value [IsFiniteMeasure μ] (a : ℂ) (hρ : 0 < ρ)
    (ht : Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (truncatedCauchy (tracePush μ a ρ) (traceZoom a ρ p)) (𝓝[>] 0) (𝓝 c) := by
  refine (ht.comp (trace_zoom_tends hρ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (trace_push_transform μ a p hρ (show 0 < r from hr)).symm

end BandGap

end Directions
