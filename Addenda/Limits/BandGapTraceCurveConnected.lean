module

public import Addenda.Limits.BandGapTraceCurveProper

/-!
# Connected analytic zero sets and entire equations for Cauchy principal values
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


theorem analytic_curve_null (μ : Measure ℂ) [IsFiniteMeasure μ] {U : Set (ℂ × ℂ)}
    (hf : AnalyticOnNhd ℂ F U) (hu : IsPreconnected U) (hn : ∃ q ∈ U, F q ≠ 0) :
    μ {p | ZeroLineDensity μ p ∧ ∃ c : ℂ, (p,c) ∈ U ∧ F (p,c) = 0 ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} = 0 := by
  obtain ⟨q,hq,hv⟩ := hn
  refine measure_mono_null ?_ (proper_curve_null μ F)
  rintro p ⟨hd,c,hc,he,ht⟩
  exact ⟨hd,c,⟨hf _ hc,he,fun h =>
    hv (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hu hc h hq)⟩,ht⟩

theorem analytic_curve_carried (μ : Measure ℂ) [IsFiniteMeasure μ] {U : Set (ℂ × ℂ)}
    (hf : AnalyticOnNhd ℂ F U) (hu : IsPreconnected U) (hn : ∃ q ∈ U, F q ≠ 0) :
    LengthCarried (μ.restrict {p | ∃ c : ℂ, (p,c) ∈ U ∧ F (p,c) = 0 ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)}) := by
  apply carried_of_ambient_positive
  refine measure_mono_null ?_ (analytic_curve_null μ hf hu hn)
  exact fun _ hp => ⟨hp.2,hp.1⟩

theorem entire_curve_null (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hf : AnalyticOnNhd ℂ F Set.univ) (hn : ∃ q, F q ≠ 0) :
    μ {p | ZeroLineDensity μ p ∧ ∃ c : ℂ, F (p,c) = 0 ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} = 0 := by
  obtain ⟨q,hq⟩ := hn
  simpa only [Set.mem_univ,true_and] using
    analytic_curve_null μ hf isPreconnected_univ ⟨q,Set.mem_univ _,hq⟩

theorem entire_curve_carried (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hf : AnalyticOnNhd ℂ F Set.univ) (hn : ∃ q, F q ≠ 0) :
    LengthCarried (μ.restrict {p | ∃ c : ℂ, F (p,c) = 0 ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)}) := by
  apply carried_of_ambient_positive
  refine measure_mono_null ?_ (entire_curve_null μ hf hn)
  exact fun _ hp => ⟨hp.2,hp.1⟩

end BandGap

end Directions
