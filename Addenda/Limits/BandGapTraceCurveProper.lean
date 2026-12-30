module

public import Addenda.Limits.BandGapTraceCurveFibre

/-!
# The graph of the principal value avoids all proper analytic germs at zero-density points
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


theorem graph_sites_singleton_null (μ : Measure ℂ) [IsFiniteMeasure μ]
    {G : Set (ℂ × ℂ)} (ha : ∀ q ∈ G, q.1 = a) : μ (graphSites μ G) = 0 := by
  by_contra hn
  obtain ⟨p,hd,c,hc,ht⟩ := nonempty_of_measure_ne_zero hn
  refine hn (measure_mono_null ?_ (principal_level_null_free μ c))
  rintro z ⟨hz,w,hw,_⟩
  have he : z = p := (ha _ hw).trans (ha _ hc).symm
  exact ⟨hz,by rwa [he]⟩

theorem flat_vertical_graph_null (μ : Measure ℂ) [IsFiniteMeasure μ] (F : ℂ × ℂ → ℂ) :
    μ (graphSites μ {q | AnalyticAt ℂ F q ∧ (¬ ∀ᶠ u in 𝓝 q, F u = 0) ∧
      ∀ᶠ w in 𝓝 q.2, F (q.1,w) = 0}) = 0 := by
  apply graph_sites_local_null
  rintro q ⟨hf,hn,_⟩
  refine ⟨_,vertical_fibre_isolated hf hn,graph_sites_singleton_null μ (a := q.1) ?_⟩
  rintro x ⟨⟨_,_,he⟩,hv⟩
  exact hv he

/-- All proper analytic germs of the given function, with no assumptions off the level. -/
def properTraceCurve (F : ℂ × ℂ → ℂ) :=
  {q | AnalyticAt ℂ F q ∧ F q = 0 ∧ ¬ ∀ᶠ u in 𝓝 q, F u = 0}

theorem proper_curve_null (μ : Measure ℂ) [IsFiniteMeasure μ] (F : ℂ × ℂ → ℂ) :
    μ (graphSites μ (properTraceCurve F)) = 0 := by
  refine measure_mono_null ?_ (measure_union_null
    (finite_vertical_graph_null μ F) (flat_vertical_graph_null μ F))
  rintro p ⟨hd,c,⟨hf,hz,hn⟩,ht⟩
  by_cases he : ∀ᶠ w in 𝓝 c, F (p,w) = 0
  · exact Or.inr ⟨hd,c,⟨hf,hn,he⟩,ht⟩
  exact Or.inl ⟨hd,c,⟨hf,hz,he⟩,ht⟩

theorem proper_curve_carried (μ : Measure ℂ) [IsFiniteMeasure μ] (F : ℂ × ℂ → ℂ) :
    LengthCarried (μ.restrict {p | ∃ c : ℂ, (p,c) ∈ properTraceCurve F ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)}) := by
  apply carried_of_ambient_positive
  refine measure_mono_null ?_ (proper_curve_null μ F)
  exact fun _ hp => ⟨hp.2,hp.1⟩

end BandGap

end Directions
