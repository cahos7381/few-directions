module

public import Directions.Reduction.BandGapTangentApprox

/-!
# Continuous approximations of compact sets of reconstructible pairs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {K : Set (ℂ × ℂ)} {e f : ℂ × ℂ} {r δ : ℝ}

/-- A nonnegative test equal to δ on K and zero away from the δ-neighborhood. -/
def tube (K : Set (ℂ × ℂ)) (δ : ℝ) (e : ℂ × ℂ) :=
  max (δ - Metric.infDist e K) 0

theorem tube_nonneg (K : Set (ℂ × ℂ)) (δ : ℝ) (e : ℂ × ℂ) : 0 ≤ tube K δ e :=
  le_max_right _ _

theorem tube_bound (K : Set (ℂ × ℂ)) (hd : 0 < δ) (e : ℂ × ℂ) : ‖tube K δ e‖ ≤ δ := by
  rw [Real.norm_of_nonneg (tube_nonneg ..)]
  exact max_le (sub_le_self _ Metric.infDist_nonneg) hd.le

theorem tube_lip_aux {α : Type} [MetricSpace α] (K : Set α) (δ : ℝ) (x y : α) :
    dist (max (δ - Metric.infDist x K) 0) (max (δ - Metric.infDist y K) 0) ≤ dist x y := by
  simpa only [zero_add, NNReal.coe_one, one_mul] using
    (((LipschitzWith.const δ).sub (Metric.lipschitz_infDist_pt K)).max_const 0).dist_le_mul x y

theorem tube_lip (K : Set (ℂ × ℂ)) (δ : ℝ) : LipschitzWith 1 (tube K δ) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [tube, NNReal.coe_one, one_mul] using tube_lip_aux K δ x y

theorem tube_lip_left (K : Set (ℂ × ℂ)) (δ : ℝ) (x y z : ℂ) :
    |tube K δ (x,z) - tube K δ (y,z)| ≤ dist x y := by
  simpa only [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
    NNReal.coe_one, one_mul] using (tube_lip K δ).dist_le_mul (x,z) (y,z)

theorem tube_integrable (K : Set (ℂ × ℂ)) (hd : 0 < δ) (μ : Measure (ℂ × ℂ))
    [IsFiniteMeasure μ] : Integrable (tube K δ) μ :=
  Integrable.of_bound (tube_lip K δ).continuous.aestronglyMeasurable δ
    (Eventually.of_forall (tube_bound K hd))

theorem tube_lower (hk : IsCompact K) (hd : 0 < δ) (μ : Measure (ℂ × ℂ))
    [IsFiniteMeasure μ] : δ * μ.real K ≤ ∫ e, tube K δ e ∂μ := by
  have hm := hk.isClosed.measurableSet
  have hi := (integrable_const (μ := μ) (1:ℝ)).indicator hm
  rw [← integral_indicator_one hm, ← integral_const_mul]
  refine integral_mono (hi.const_mul δ) (tube_integrable K hd μ) (fun e => ?_)
  by_cases he : e ∈ K
  · simp [he, tube, Metric.infDist_zero_of_mem he, max_eq_left hd.le]
  simpa [he] using tube_nonneg K δ e

theorem tube_upper (hk : K.Nonempty) (hd : 0 < δ) (P : Finset ℂ) :
    (∑ e ∈ P ×ˢ P, tube K δ e) ≤ (closePairs P K δ).card * δ := by
  rw [← nsmul_eq_mul, ← sum_const, closePairs, sum_filter]
  refine sum_le_sum fun e _ => ?_
  split
  · exact (le_abs_self _).trans (tube_bound K hd e)
  · next h =>
      have hx : δ ≤ Metric.infDist e K := le_of_not_gt
        (fun hlt => h ((Metric.infDist_lt_iff hk).mp hlt))
      exact max_le (sub_nonpos.mpr hx) le_rfl

end BandGap

end Directions
