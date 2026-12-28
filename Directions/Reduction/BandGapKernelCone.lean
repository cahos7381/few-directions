module

public import Directions.Reduction.BandGapKernelLipschitz
public import Directions.Reduction.BandGapKernelCircle

/-!
# Testing the finite linear approximation on a small ball
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

/-- A continuous test supported on a prescribed open ball. -/
def cone (p : ℂ) (r : ℝ) (z : ℂ) := max 0 (r - ‖p-z‖)

variable {P : Finset ℂ} {A C p z : ℂ} {r δ : ℝ}

theorem cone_nonneg (p : ℂ) (r : ℝ) (z : ℂ) : 0 ≤ cone p r z := le_max_left _ _

theorem cone_le (p z : ℂ) (hr : r ≤ 1) : |cone p r z| ≤ 1 := by
  rw [abs_of_nonneg (cone_nonneg ..)]
  exact max_le zero_le_one ((sub_le_self _ (norm_nonneg _)).trans hr)

theorem cone_cont (p : ℂ) (r : ℝ) : Continuous (cone p r) :=
  continuous_const.max (continuous_const.sub (continuous_const.sub continuous_id).norm)

theorem cone_pos : cone p r z ≠ 0 ↔ ‖p-z‖ < r := by
  rw [← (cone_nonneg p r z).lt_iff_ne', cone, lt_max_iff, sub_pos]
  simp

theorem cone_integral {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hs : 0 < μ (Metric.ball p r)) (hr : r ≤ 1) : 0 < ∫ z, cone p r z ∂μ := by
  have hi : Integrable (cone p r) μ := by
    refine Integrable.of_bound (cone_cont p r).aestronglyMeasurable 1 (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact cone_le p z hr
  have hb : Metric.ball p r ⊆ Function.support (cone p r) := by
    intro z hz
    rw [Function.mem_support, cone_pos]
    rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at hz
  exact (integral_pos_iff_support_of_nonneg (cone_nonneg p r) hi).mpr
    (hs.trans_le (measure_mono hb))

theorem cone_estimate (hp : P.Nonempty) (hf : Fits P A C δ) (hr : r ≤ 1) (p : ℂ) :
    ‖spinGap P A C p‖ * ‖empirical P (fun z => (cone p r z : ℂ))‖ ≤
    δ + (‖A‖ + ‖C‖ + 6) * r * ‖empirical P (fun z => (cone p r z : ℂ))‖ := by
  have hb := hf (cone p r) (fun z _ => cone_le p z hr)
  have hl := empirical_local (P := P) (w := cone p r)
    (f := fun z => spinGap P A C p - spinGap P A C z)
    (L := (‖A‖ + ‖C‖ + 6) * r) (fun z _ => cone_nonneg p r z)
    (fun z _ h => (gap_lip hp A C p z).trans
      (mul_le_mul_of_nonneg_left (cone_pos.mp h).le (by positivity)))
  rw [← norm_mul]
  have he : spinGap P A C p * empirical P (fun z => (cone p r z : ℂ)) =
      empirical P (fun z => spinGap P A C z * (cone p r z : ℂ)) +
      empirical P (fun z => (spinGap P A C p - spinGap P A C z) * (cone p r z : ℂ)) := by
    simp only [empirical, sub_mul, sum_sub_distrib, ← mul_div_assoc, ← add_div, mul_sum]
    ring
  rw [he]
  exact norm_add_le_of_le hb hl

end BandGap

end Directions
