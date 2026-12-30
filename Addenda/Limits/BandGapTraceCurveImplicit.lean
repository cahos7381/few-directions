module

public import Addenda.Limits.BandGapTraceCurveVertical

/-!
# A countable implicit-graph cover of the regular vertical locus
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


theorem trace_implicit_at (hf : AnalyticAt ℂ F q) (hv : traceVertical F q ≠ 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h q.1 ∧
      ∀ᶠ v in 𝓝 q, F v = F q → h v.1 = v.2 := by
  have hc : ContDiffAt ℂ ω F q := hf.contDiffAt
  have hI : (fderiv ℂ F q ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible :=
    trace_scalar_invertible _ hv
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  refine ⟨hc.implicitFunction hn hI,(hc.contDiffAt_implicitFunction hn hI).analyticAt,?_⟩
  exact (hc.eventually_apply_eq_iff_implicitFunction hn hI).mono fun _ h => h.mp

/-- The part of a complex relation met by principal values at zero-density points. -/
def graphSites (μ : Measure ℂ) (G : Set (ℂ × ℂ)) :=
  {p | ZeroLineDensity μ p ∧ ∃ c : ℂ, (p,c) ∈ G ∧
    Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)}

theorem graph_sites_local_null (μ : Measure ℂ) {G : Set (ℂ × ℂ)}
    (hl : ∀ q ∈ G, ∃ V ∈ 𝓝 q, μ (graphSites μ (G ∩ V)) = 0) :
    μ (graphSites μ G) = 0 := by
  choose! V hv hm using hl
  obtain ⟨A,ha,hc,hq⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (fun q h => mem_nhdsWithin_of_mem_nhds (hv q h))
  have hw : μ (⋃ q ∈ A, graphSites μ (G ∩ V q)) = 0 :=
    (measure_biUnion_null_iff hc).mpr fun q h => hm q (ha h)
  refine measure_mono_null ?_ hw
  rintro p ⟨hd,c,hc,ht⟩
  obtain ⟨q,hq,he⟩ := Set.mem_iUnion₂.mp (hq hc)
  exact Set.mem_iUnion₂.mpr ⟨q,hq,hd,c,⟨hc,he⟩,ht⟩

theorem regular_graph_null (μ : Measure ℂ) [IsFiniteMeasure μ] (F : ℂ × ℂ → ℂ) :
    μ (graphSites μ {q | AnalyticAt ℂ F q ∧ F q = 0 ∧ traceVertical F q ≠ 0}) = 0 := by
  apply graph_sites_local_null
  rintro q ⟨hf,hq,hv⟩
  obtain ⟨h,hh,hu⟩ := trace_implicit_at hf hv
  let S := {p | AnalyticAt ℂ h p}
  have hs : AnalyticOnNhd ℂ h S := fun _ hp => hp
  have hn : ∀ᶠ v : ℂ × ℂ in 𝓝 q, v.1 ∈ S :=
    continuousAt_fst.eventually hh.eventually_analyticAt
  refine ⟨_,hu.and hn,measure_mono_null ?_ (analytic_level_null μ hs)⟩
  rintro p ⟨hd,c,⟨⟨_,hc,_⟩,he,hp⟩,ht⟩
  refine ⟨hp,hd,?_⟩
  rw [show h p = c from he (hc.trans hq.symm)]
  exact ht

end BandGap

end Directions
