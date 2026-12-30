module

public import Addenda.Limits.BandGapTracePolarGerms

/-!
# Polar targets of nonconstant analytic combinations on connected sets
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


theorem analytic_image_null (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hf : AnalyticOnNhd ℂ F U) (hu : IsPreconnected U)
    (hn : ∃ q ∈ U, ∃ u ∈ U, F q ≠ F u)
    (hs : MeasurableSet T) (hp : logPolar T) :
    μ {p | ZeroLineDensity μ p ∧ ∃ c : ℂ, (p,c) ∈ U ∧ F (p,c) ∈ T ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} = 0 := by
  obtain ⟨q,hq,u,hu',hv⟩ := hn
  refine measure_mono_null ?_ (proper_image_null μ F hs hp)
  rintro p ⟨hd,c,hc,he,ht⟩
  refine ⟨hd,c,⟨hf _ hc,fun h => ?_,he⟩,ht⟩
  have ha : AnalyticOnNhd ℂ (fun _ : ℂ × ℂ => F (p,c)) U := fun _ _ => analyticAt_const
  have hb := hf.eqOn_of_preconnected_of_eventuallyEq ha hu hc h
  exact hv ((hb hq).trans (hb hu').symm)

theorem analytic_image_carried (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hf : AnalyticOnNhd ℂ F U) (hu : IsPreconnected U)
    (hn : ∃ q ∈ U, ∃ u ∈ U, F q ≠ F u)
    (hs : MeasurableSet T) (hp : logPolar T) :
    LengthCarried (μ.restrict {p | ∃ c : ℂ, (p,c) ∈ U ∧ F (p,c) ∈ T ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)}) := by
  apply carried_of_ambient_positive
  refine measure_mono_null ?_ (analytic_image_null μ hf hu hn hs hp)
  exact fun _ hp => ⟨hp.2,hp.1⟩

theorem entire_image_null (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hf : AnalyticOnNhd ℂ F Set.univ) (hn : ∃ q u, F q ≠ F u)
    (hs : MeasurableSet T) (hp : logPolar T) :
    μ {p | ZeroLineDensity μ p ∧ ∃ c : ℂ, F (p,c) ∈ T ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} = 0 := by
  obtain ⟨q,u,hv⟩ := hn
  simpa only [Set.mem_univ,true_and] using analytic_image_null μ hf isPreconnected_univ
    ⟨q,Set.mem_univ _,u,Set.mem_univ _,hv⟩ hs hp

theorem entire_image_carried (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hf : AnalyticOnNhd ℂ F Set.univ) (hn : ∃ q u, F q ≠ F u)
    (hs : MeasurableSet T) (hp : logPolar T) :
    LengthCarried (μ.restrict {p | ∃ c : ℂ, F (p,c) ∈ T ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)}) := by
  apply carried_of_ambient_positive
  refine measure_mono_null ?_ (entire_image_null μ hf hn hs hp)
  exact fun _ hp => ⟨hp.2,hp.1⟩

end BandGap

end Directions
