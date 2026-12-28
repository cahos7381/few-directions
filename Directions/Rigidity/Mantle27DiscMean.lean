module

public import Directions.Rigidity.Mantle27DiscKernel

/-!
# Circle means of positive logarithmic potentials and their local defects
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


namespace Disc

open Real Metric
variable {μ ν ρ : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  {B r t R c C e : ℝ} {z w a : ℂ} {F : ℂ → ℂ} {K D : Set ℂ} {u g : ℂ → ℝ}

theorem continuous_clipped (hr : 0 < r) :
    Continuous (Function.uncurry (clipped r)) := by
  unfold Function.uncurry clipped
  exact (continuous_const.max (continuous_fst.sub continuous_snd).norm).log
    (fun _ => (hr.trans_le (le_max_left ..)).ne')

theorem BoundedMass.clipped_int (h : BoundedMass μ) (hr : 0 < r) (z : ℂ) :
    Integrable (clipped r z) μ := by
  obtain ⟨_,hb⟩ := h
  exact Frost.continuous_integrable hb ((continuous_clipped hr).comp
    (continuous_const.prodMk continuous_id))

theorem BoundedMass.turn_int (h : BoundedMass μ) (hr : 0 < r) (z : ℂ) :
    Integrable (Function.uncurry (fun w θ => kernel (circleMap z r θ) w)) (μ.prod turn) := by
  have hm : Measurable (Function.uncurry (fun w θ => kernel (circleMap z r θ) w)) := by
    unfold Function.uncurry kernel
    fun_prop
  obtain ⟨B,hb⟩ := h
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun w => kernel_int hr z w,?_⟩
  apply Integrable.of_bound hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    ((2*π)*(2*(‖z‖+r+B)-log r))
  filter_upwards [hb] with w hw
  change ‖∫ θ, ‖kernel (circleMap z r θ) w‖ ∂turn‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact kernel_turn_bound hr z hw

theorem BoundedMass.circle_int (h : BoundedMass μ) (hr : 0 < r) (z : ℂ) :
    CircleIntegrable (potential μ) z r :=
  turn_integrable.mpr (h.turn_int hr z).integral_prod_right

theorem BoundedMass.circle (h : BoundedMass μ) (hr : 0 < r) (z : ℂ) :
    circleAverage (potential μ) z r = ∫ w, clipped r z w ∂μ := by
  rw [turn_average]
  unfold potential
  rw [← integral_integral_swap (h.turn_int hr z)]
  simp_rw [kernel_turn hr]
  rw [integral_const_mul,← mul_assoc,inv_mul_cancel₀ two_pi_pos.ne',one_mul]

theorem BoundedMass.defect (h : BoundedMass μ) (hr : 0 < r) (hz : RegularAt μ z) :
    circleAverage (potential μ) z r - potential μ z =
      ∫ w, Frost.cutoff r ‖z-w‖ ∂μ := by
  rw [h.circle hr,potential,← integral_sub (h.clipped_int hr z) hz.1]
  rfl

theorem BoundedMass.submean (h : BoundedMass μ) (hr : 0 < r) (hz : RegularAt μ z) :
    potential μ z ≤ circleAverage (potential μ) z r := by
  rw [← sub_nonneg,h.defect hr hz]
  exact integral_nonneg_of_ae (hz.2.mono fun _ hw =>
    Frost.cutoff_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr hw)))

theorem BoundedMass.off_mean (h : BoundedMass μ) (hr : 0 < r)
    (hz : ∀ᵐ w ∂μ, r ≤ ‖z-w‖) :
    circleAverage (potential μ) z r = potential μ z := by
  rw [h.circle hr]
  exact integral_congr_ae (hz.mono fun _ hw => congrArg log (max_eq_right hw))

theorem BoundedMass.off_regular (h : BoundedMass μ) (hr : 0 < r)
    (hz : ∀ᵐ w ∂μ, r ≤ ‖z-w‖) : RegularAt μ z :=
  ⟨(h.clipped_int hr z).congr (hz.mono fun _ hw => congrArg log (max_eq_right hw)),
    hz.mono fun _ hw => sub_ne_zero.mp (norm_pos_iff.mp (hr.trans_le hw))⟩

end Disc

end Directions.Mantle
