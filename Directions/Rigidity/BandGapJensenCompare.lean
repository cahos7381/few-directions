module

public import Directions.Rigidity.BandGapJensenFubini

/-!
# Local comparison of potentials controls logarithmic gains after harmonic terms cancel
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


theorem harmonic_term (hf : AnalyticOnNhd ℂ F (closedBall z |r|)) :
    CircleIntegrable (fun x => (F x).re) z r ∧
    Real.circleAverage (fun x => (F x).re) z r = (F z).re := by
  have h := hf.cexp
  constructor
  · simpa only [Complex.norm_exp, Real.log_exp] using
      ((h.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
        (c:=z) (R:=r))
  · simpa only [Complex.norm_exp, Real.log_exp] using
      h.circleAverage_log_norm_of_ne_zero (fun x _ => Complex.exp_ne_zero _)

theorem gain_compare [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (hn : LogRegular ν z) (he : LogRegular η z) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ F (closedBall z |r|))
    (h : ∀ x ∈ sphere z |r|, planeLog ν x - (F x).re - (planeLog ν z - (F z).re) ≤
      C * (planeLog η x - planeLog η z)) :
    diskGain ν z r ≤ C * diskGain η z r := by
  obtain ⟨hi,hm⟩ := harmonic_term hf
  have h₁ := plane_log_integrable hn hr
  have h₂ := plane_log_integrable he hr
  let b := planeLog ν z - (F z).re
  have h₃ := circleIntegrable_const b z r
  have h₄ := circleIntegrable_const (planeLog η z) z r
  have ha := Real.circleAverage_mono ((h₁.sub hi).sub h₃)
    ((h₂.sub h₄).const_smul (a:=C)) h
  rw [Real.circleAverage_sub (h₁.sub hi) h₃,Real.circleAverage_sub h₁ hi,hm,
    Real.circleAverage_smul,Real.circleAverage_sub h₂ h₄,Real.circleAverage_const,
    Real.circleAverage_const,smul_eq_mul,plane_log_average hn hr,plane_log_average he hr] at ha
  unfold b planeLog at ha
  unfold diskGain
  linarith

end BandGap

end Directions
