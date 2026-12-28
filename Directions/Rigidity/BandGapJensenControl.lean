module

public import Directions.Rigidity.BandGapJensenContact

/-!
# Absolute continuity and vanishing mass on upper contact sets
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν ξ ω η : Measure ℂ} {z w v : ℂ} {D t : ℝ≥0∞}
variable {r s R a u B C : ℝ} {S T : Set ℂ}


open scoped Real
open Mantle


variable {F : ℂ → ℂ}


theorem contact_dominated [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (hw : ω ≤ ν) (hC : 0 ≤ C)
    (h : ∀ᵐ z ∂ω, LogRegular ν z ∧ LogRegular η z ∧ AnalyticAt ℂ F z ∧
      upperContact ν η F C z) : ω ≤ ENNReal.ofReal C • η := by
  have := isFiniteMeasure_of_le ν hw
  refine excess_dominates ENNReal.ofReal_ne_top ?_
  filter_upwards [h] with z hz
  exact contact_compare hw hz.1 hz.2.1 hz.2.2.1 hC hz.2.2.2

theorem contact_absolute [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (hw : ω ≤ ν)
    (h : ∀ᵐ z ∂ω, LogRegular ν z ∧ LogRegular η z ∧
      ∃ F C, AnalyticAt ℂ F z ∧ 0 ≤ C ∧ upperContact ν η F C z) : ω ≪ η := by
  have := isFiniteMeasure_of_le ν hw
  apply excess_absolute
  filter_upwards [h] with z hz
  obtain ⟨hn,he,F,C,hf,hC,hc⟩ := hz
  exact ⟨ENNReal.ofReal C,ENNReal.ofReal_ne_top,contact_compare hw hn he hf hC hc⟩

theorem length_contact_zero [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (hd : LengthDiffuse ω) (hc : LengthCarried η) (hw : ω ≤ ν)
    (h : ∀ᵐ z ∂ω, LogRegular ν z ∧ LogRegular η z ∧
      ∃ F C, AnalyticAt ℂ F z ∧ 0 ≤ C ∧ upperContact ν η F C z) : ω = 0 := by
  exact diffuse_ac_carried_zero hd hc (contact_absolute hw h)

end BandGap

end Directions
