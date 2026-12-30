module

public import Directions.Rigidity.BandGapJensenControl

/-!
# Jensen comparison at contact points and vanishing of the excess mass
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

open BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν ξ ω η : Measure ℂ} {z w v : ℂ} {D t : ℝ≥0∞}
variable {r s R a u B C : ℝ} {S T : Set ℂ}


variable {F : ℂ → ℂ}

theorem jamison_band_jensen_dominates [IsFiniteMeasure ω] [IsFiniteMeasure η] (hD : D ≠ ⊤)
    (h : ∀ᵐ z ∂ω, CompareExcessAt ω η z D) : ω ≤ D • η :=
  excess_dominates hD h

theorem jamison_band_jensen_ac [IsFiniteMeasure ω] [IsFiniteMeasure η]
    (h : ∀ᵐ z ∂ω, ∃ D, D ≠ ⊤ ∧ CompareExcessAt ω η z D) : ω ≪ η :=
  excess_absolute h

theorem jamison_band_jensen_average [IsFiniteMeasure μ] (h : LogRegular μ z) (hr : 0 < r) :
    Real.circleAverage (planeLog μ) z r = ∫ w, Real.log (max r ‖z-w‖) ∂μ :=
  plane_log_average h hr

theorem jamison_band_jensen_contact [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (hw : ω ≤ ν) (hC : 0 ≤ C)
    (h : ∀ᵐ z ∂ω, LogRegular ν z ∧ LogRegular η z ∧ AnalyticAt ℂ F z ∧
      upperContact ν η F C z) : ω ≤ ENNReal.ofReal C • η :=
  contact_dominated hw hC h

theorem jamison_band_jensen_length [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (hd : LengthDiffuse ω) (hc : LengthCarried η) (hw : ω ≤ ν)
    (h : ∀ᵐ z ∂ω, LogRegular ν z ∧ LogRegular η z ∧
      ∃ F C, AnalyticAt ℂ F z ∧ 0 ≤ C ∧ upperContact ν η F C z) : ω = 0 :=
  length_contact_zero hd hc hw h

end Directions
