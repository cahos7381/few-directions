/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalAffinePoint

/-!
# Inversion on the compactified line
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace Directions.BandGap.Lift

attribute [local instance] pointMetric pointMeasurable pointBorel
variable {E : Type*} [NormedField E]

def pointInv (z : OnePoint E) : OnePoint E :=
  if z = OnePoint.some 0 then OnePoint.infty else OnePoint.some (unpoint z)⁻¹

theorem pointInv_zero : pointInv (OnePoint.some (0:E)) = OnePoint.infty := by
  simp [pointInv]

theorem pointInv_infty : pointInv (OnePoint.infty : OnePoint E) = OnePoint.some 0 := by
  simp [pointInv,unpoint]

theorem pointInv_some {x : E} (hx : x ≠ 0) :
    pointInv (OnePoint.some x) = OnePoint.some x⁻¹ := by
  simp [pointInv,unpoint,hx]

theorem pointInv_involutive : Function.Involutive (pointInv : OnePoint E → OnePoint E) := by
  intro z
  induction z using OnePoint.rec with
  | infty => rw [pointInv_infty,pointInv_zero]
  | coe x =>
    by_cases hx : x = 0
    · rw [hx,pointInv_zero,pointInv_infty]
    rw [pointInv_some hx,pointInv_some (inv_ne_zero hx),inv_inv]

theorem continuous_pointInv [ProperSpace E] : Continuous (pointInv : OnePoint E → OnePoint E) := by
  rw [OnePoint.continuous_iff,pointInv_infty,coclosedCompact_eq_cocompact]
  constructor
  · have he : Tendsto (fun x : E => x⁻¹) (cocompact E) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_inv]
      exact tendsto_norm_cocompact_atTop.inv_tendsto_atTop
    apply (OnePoint.continuous_coe.continuousAt.tendsto.comp he).congr'
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop 0)]
      with x hx
    exact (pointInv_some (norm_pos_iff.mp hx)).symm
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    rw [ContinuousAt,pointInv_zero]
    apply tendsto_point_of_large
    intro M
    let B := max M 1
    have hb : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    filter_upwards [Metric.ball_mem_nhds (0:E) (inv_pos.mpr hb)] with z hz y hy
    by_cases he : z = 0
    · rw [he,pointInv_zero] at hy
      exact False.elim (OnePoint.infty_ne_coe _ hy)
    rw [pointInv_some he,OnePoint.some_eq_iff] at hy
    rw [← hy,norm_inv]
    rw [Metric.mem_ball,dist_zero_right] at hz
    exact lt_of_le_of_lt (le_max_left M 1)
      (by simpa only [one_div,inv_inv] using one_div_lt_one_div_of_lt (norm_pos_iff.mpr he) hz)
  have he : ContinuousAt (fun t : E => t⁻¹) x := continuousAt_id.inv₀ hx
  apply (OnePoint.continuous_coe.continuousAt.comp he).congr_of_eventuallyEq
  filter_upwards [continuousAt_id.eventually_ne hx] with y hy
  exact pointInv_some hy

end Directions.BandGap.Lift
