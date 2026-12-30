module

public import Addenda.Limits.BandGapTracePolarFactor

/-!
# Nonconstant analytic images of the graph avoid polar sets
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


theorem horizontal_polar_graph_null (μ : Measure ℂ) [IsFiniteMeasure μ] (F : ℂ × ℂ → ℂ)
    (hs : MeasurableSet T) (hp : logPolar T) :
    μ (graphSites μ {q | AnalyticAt ℂ F q ∧ (∀ᶠ u in 𝓝 q, traceVertical F u = 0) ∧
      traceHorizontal F q ≠ 0 ∧ F q ∈ T}) = 0 := by
  apply graph_sites_local_null
  rintro q ⟨hf,hv,hh,_⟩
  have ha : AnalyticAt ℂ (fun z => F (z,q.2)) q.1 :=
    hf.comp (f := fun z => (z,q.2)) (x := q.1) (analyticAt_id.prod analyticAt_const)
  have hd : deriv (fun z => F (z,q.2)) q.1 ≠ 0 := by rwa [trace_horizontal_deriv hf]
  obtain ⟨S,hS,hm⟩ := horizontal_polar_patch μ ha hd hs hp
  have hw : ∀ᶠ u : ℂ × ℂ in 𝓝 q, u.1 ∈ S := continuousAt_fst.eventually hS
  refine ⟨_,hw.and (trace_factor_horizontal hf hv),measure_mono_null ?_ hm⟩
  rintro p ⟨hb,c,⟨⟨_,_,_,ht⟩,hs,he⟩,hp⟩
  exact ⟨hs,trace_value_mem hb hp,he ▸ ht⟩

/-- Points where the analytic function has a nonconstant germ and takes a polar value. -/
def properTraceImage (F : ℂ × ℂ → ℂ) (T : Set ℂ) :=
  {q | AnalyticAt ℂ F q ∧ (¬ ∀ᶠ u in 𝓝 q, F u = F q) ∧ F q ∈ T}

theorem proper_image_null (μ : Measure ℂ) [IsFiniteMeasure μ] (F : ℂ × ℂ → ℂ)
    (hs : MeasurableSet T) (hp : logPolar T) :
    μ (graphSites μ (properTraceImage F T)) = 0 := by
  refine measure_mono_null ?_ (measure_union_null (vertical_polar_graph_null μ F hs hp)
    (measure_union_null (horizontal_polar_graph_null μ F hs hp)
      (proper_curve_null μ (traceHorizontal F))))
  rintro p ⟨hd,c,⟨hf,hn,he⟩,ht⟩
  by_cases hv : ∀ᶠ u in 𝓝 (p,c), traceVertical F u = 0
  · by_cases hh : traceHorizontal F (p,c) = 0
    · exact Or.inr (Or.inr ⟨hd,c,⟨trace_horizontal_analytic hf,hh,
        fun h => hn (trace_both_flat hf hv h)⟩,ht⟩)
    exact Or.inr (Or.inl ⟨hd,c,⟨hf,hv,hh,he⟩,ht⟩)
  exact Or.inl ⟨hd,c,⟨hf,hv,he⟩,ht⟩

theorem proper_image_carried (μ : Measure ℂ) [IsFiniteMeasure μ] (F : ℂ × ℂ → ℂ)
    (hs : MeasurableSet T) (hp : logPolar T) :
    LengthCarried (μ.restrict {p | ∃ c : ℂ, (p,c) ∈ properTraceImage F T ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)}) := by
  apply carried_of_ambient_positive
  refine measure_mono_null ?_ (proper_image_null μ F hs hp)
  exact fun _ hp => ⟨hp.2,hp.1⟩

end BandGap

end Directions
