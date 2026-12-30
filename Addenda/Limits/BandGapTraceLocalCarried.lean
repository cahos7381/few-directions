module

public import Addenda.Limits.BandGapTraceLocalMain

/-!
# A common countable cover by finite-length Borel sets for analytic levels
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


theorem carried_of_ambient_positive (μ : Measure ℂ) [IsFiniteMeasure μ]
    (h : μ {p ∈ S | ZeroLineDensity μ p} = 0) : LengthCarried (μ.restrict S) := by
  refine ⟨upperDensityBorel μ,upper_borel_finite μ,?_⟩
  rw [Measure.restrict_apply (MeasurableSet.iUnion (upper_borel_measurable μ)).compl]
  refine measure_mono_null ?_ h
  rintro p ⟨hp,hs⟩
  exact ⟨hs,Classical.byContradiction fun hd => hp (upper_borel_cover hd)⟩

theorem analytic_level_carried (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hh : AnalyticOnNhd ℂ h S) :
    LengthCarried (μ.restrict {p ∈ S |
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 (h p))}) := by
  apply carried_of_ambient_positive
  refine measure_mono_null ?_ (analytic_level_null μ hh)
  rintro p ⟨⟨hs,ht⟩,hd⟩
  exact ⟨hs,hd,ht⟩

theorem analytic_polar_carried (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hh : AnalyticOnNhd ℂ h S) (hs : MeasurableSet T) (hp : logPolar T) :
    LengthCarried (μ.restrict {p ∈ S | ∃ c : ℂ, c + h p ∈ T ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)}) := by
  apply carried_of_ambient_positive
  refine measure_mono_null ?_ (analytic_field_null μ hh hs hp)
  rintro p ⟨⟨hs,ht⟩,hd⟩
  exact ⟨hs,hd,ht⟩

end BandGap

end Directions
