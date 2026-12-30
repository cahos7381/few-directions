module

public import Addenda.Limits.BandGapTracePolarWindow

/-!
# Critical points of a vertically nonconstant analytic map lie on a proper analytic curve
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

variable {F : ℂ × ℂ → ℂ} {q : ℂ × ℂ} {n : ℕ}
open scoped ContDiff

variable {φ : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}


theorem regular_polar_graph_null (μ : Measure ℂ) [IsFiniteMeasure μ] (F : ℂ × ℂ → ℂ)
    (hs : MeasurableSet T) (hp : logPolar T) :
    μ (graphSites μ {q | AnalyticAt ℂ F q ∧ traceVertical F q ≠ 0 ∧ F q ∈ T}) = 0 := by
  apply graph_sites_local_null
  rintro q ⟨hf,hv,_⟩
  obtain ⟨ρ,L,H,U,hρ,hL,hH,hU,ho,hc,hw,ha⟩ := vertical_patch hf hv
  let ν := tracePush μ q.1 ρ
  let _ := trace_push_finite μ q.1 ρ
  have hn : ν (polarWindow ν q.1 ρ F U T) = 0 :=
    polar_window_null ν hρ hL hH ho hc ha hs hp
  have hm := polar_window_measurable ν q.1 ρ ho hc hs
  refine ⟨U,hU,measure_mono_null ?_ (trace_push_preimage_null μ q.1 hρ hm hn)⟩
  rintro p ⟨hd,c,⟨⟨_,_,he⟩,hu⟩,ht⟩
  have hb : traceZoom q.1 ρ p ∈ Metric.ball 0 1 := by
    rw [mem_ball,dist_zero_right,traceZoom,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hρ,div_lt_iff₀ hρ,one_mul,← dist_eq_norm]
    exact Metric.mem_ball.mp (hw _ hu)
  have ht' := trace_push_value q.1 hρ ht
  have hg : polarGraph ν q.1 ρ (traceZoom q.1 ρ p) = (p,c) :=
    Prod.ext (trace_zoom_inv q.1 p hρ) (trace_value_eq ht')
  refine ⟨hb,trace_value_mem (trace_push_density _ hρ hd) ht',?_⟩
  rw [hg]
  exact ⟨hu,he⟩

theorem vertical_polar_graph_null (μ : Measure ℂ) [IsFiniteMeasure μ] (F : ℂ × ℂ → ℂ)
    (hs : MeasurableSet T) (hp : logPolar T) :
    μ (graphSites μ {q | AnalyticAt ℂ F q ∧
      (¬ ∀ᶠ u in 𝓝 q, traceVertical F u = 0) ∧ F q ∈ T}) = 0 := by
  refine measure_mono_null ?_ (measure_union_null
    (regular_polar_graph_null μ F hs hp) (proper_curve_null μ (traceVertical F)))
  rintro p ⟨hd,c,⟨hf,hq,he⟩,ht⟩
  by_cases hv : traceVertical F (p,c) = 0
  · exact Or.inr ⟨hd,c,⟨trace_vertical_analytic hf,hv,hq⟩,ht⟩
  exact Or.inl ⟨hd,c,⟨hf,hv,he⟩,ht⟩

end BandGap

end Directions
