module

public import Directions.Rigidity.BandGapJensenCompare

/-!
# Local maxima of a difference of log potentials force comparison at every small scale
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


theorem disk_excess_mono (h : ω ≤ ν) (z : ℂ) (r : ℝ) :
    diskExcess ω z r ≤ diskExcess ν z r := by
  exact lintegral_mono (fun _ => h _)

/-- Local contact after subtracting a scalar multiple of a second potential. -/
def upperContact (ν η : Measure ℂ) (F : ℂ → ℂ) (C : ℝ) (z : ℂ) : Prop :=
  IsLocalMax (fun x => planeLog ν x - (F x).re - C * planeLog η x) z

theorem contact_compare [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (hw : ω ≤ ν) (hn : LogRegular ν z) (he : LogRegular η z)
    (hf : AnalyticAt ℂ F z) (hC : 0 ≤ C) (hc : upperContact ν η F C z) :
    CompareExcessAt ω η z (ENNReal.ofReal C) := by
  change ∀ᶠ x in 𝓝 z, planeLog ν x - (F x).re - C * planeLog η x ≤
    planeLog ν z - (F z).re - C * planeLog η z at hc
  obtain ⟨R,hR,h⟩ := Metric.eventually_nhds_iff.mp (hf.eventually_analyticAt.and hc)
  apply Eventually.frequently
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hr₀ : 0 < r := hr.1
  have hs : AnalyticOnNhd ℂ F (closedBall z |r|) := by
    intro x hx
    rw [abs_of_pos hr₀] at hx
    exact (h ((mem_closedBall.mp hx).trans_lt hr.2)).1
  have hg := gain_compare hn he hr₀ hs (C:=C) (by
    intro x hx
    rw [abs_of_pos hr₀] at hx
    have := (h (mem_ball.mp (sphere_subset_ball hr.2 hx))).2
    linarith)
  have ht := disk_excess_mono hw z r
  rw [disk_excess_gain hn hr₀] at ht
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht,ht.trans ?_⟩
  rw [disk_excess_gain he hr₀,← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal hg

end BandGap

end Directions
