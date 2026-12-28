module

public import Directions.Rigidity.Mantle27DiscMaximum

/-!
# Continuity and exact mean identities off a charged compact set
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

theorem BoundedMass.integral_continuous (h : BoundedMass μ) {f : ℂ → ℂ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun z => ∫ w, f z w ∂μ) := by
  obtain ⟨B,hb⟩ := h
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨M,hM⟩ := ((isCompact_closedBall z 1).prod (isCompact_closedBall (0:ℂ) B)
    ).exists_bound_of_continuousOn hf.continuousOn
  refine continuousAt_of_dominated (Eventually.of_forall fun x =>
    (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ?_ (integrable_const M) ?_
  · filter_upwards [closedBall_mem_nhds z zero_lt_one] with x hx
    filter_upwards [hb] with y hy
    exact hM (x,y) ⟨hx,by simpa using hy⟩
  exact ae_of_all _ fun y => (hf.comp (continuous_id.prodMk continuous_const)).continuousAt

theorem BoundedMass.clipped_continuous (h : BoundedMass μ) (hr : 0 < r) :
    Continuous (fun z => ∫ w, clipped r z w ∂μ) :=
  h.integral_continuous (continuous_clipped hr)

theorem BoundedMass.separated (h : BoundedMass μ) (hr : 0 < r)
    (hz : ∀ᵐ w ∂μ, r ≤ ‖z-w‖) : ContinuousAt (potential μ) z := by
  have hh := half_pos hr
  apply (h.clipped_continuous hh).continuousAt.congr
  filter_upwards [ball_mem_nhds z hh] with x hx
  rw [mem_ball,dist_eq_norm,norm_sub_rev] at hx
  apply integral_congr_ae
  filter_upwards [hz] with w hw
  apply congrArg log
  apply max_eq_right
  linarith only [hw,hx,norm_sub_le_norm_sub_add_norm_sub z x w]

omit [IsFiniteMeasure μ] in
theorem separated_of_ball (hx : ∀ᵐ w ∂μ, w ∈ K) (hs : ball z r ⊆ Kᶜ) :
    ∀ᵐ w ∂μ, r ≤ ‖z-w‖ := by
  filter_upwards [hx] with w hw
  rw [← dist_eq_norm']
  exact le_of_not_gt (fun h => hs (mem_ball.mpr h) hw)

theorem BoundedMass.off_continuous (h : BoundedMass μ) (hx : ∀ᵐ w ∂μ, w ∈ K)
    (hk : IsClosed K) (hz : z ∉ K) : ContinuousAt (potential μ) z := by
  obtain ⟨s,hs,he⟩ := Metric.isOpen_iff.mp hk.isOpen_compl _ hz
  exact h.separated hs (separated_of_ball hx he)

theorem BoundedMass.off_K_regular (h : BoundedMass μ) (hx : ∀ᵐ w ∂μ, w ∈ K)
    (hk : IsClosed K) (hz : z ∉ K) : RegularAt μ z := by
  obtain ⟨s,hs,he⟩ := Metric.isOpen_iff.mp hk.isOpen_compl _ hz
  exact h.off_regular hs (separated_of_ball hx he)

theorem BoundedMass.off_K_mean (h : BoundedMass μ) (hx : ∀ᵐ w ∂μ, w ∈ K)
    (hr : 0 < r) (hs : ball z r ⊆ Kᶜ) : circleAverage (potential μ) z r = potential μ z :=
  h.off_mean hr (separated_of_ball hx hs)

end Disc

end Directions.Mantle
