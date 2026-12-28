module

public import Directions.Rigidity.BandGapSurfaceRegular

/-!
# Uniform logarithmic approximation and continuity for arbitrary power-bounded measures
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν ρ : Measure ℂ} {C α B D r : ℝ} {v x y z : ℂ} {F : ℂ → ℂ}


def smoothPlaneLog (μ : Measure ℂ) (r : ℝ) (z : ℂ) :=
  ∫ w, Real.log (max r ‖z-w‖) ∂μ

theorem smooth_plane_continuous [IsFiniteMeasure μ] (hb : ∀ᵐ x ∂μ, ‖x‖ ≤ B)
    (hr : 0 < r) : Continuous (smoothPlaneLog μ r) := by
  have hc : Continuous (Function.uncurry (fun z w : ℂ => Real.log (max r ‖z-w‖))) :=
    (continuous_const.max (continuous_fst.sub continuous_snd).norm).log
      (fun _ => (hr.trans_le (le_max_left ..)).ne')
  have hh : ∀ᵐ x ∂μ, x ∈ closedBall (0 : ℂ) B := by
    simpa only [mem_closedBall,dist_zero_right] using hb
  have hg := continuous_parametric_integral_of_continuous (μ:=μ) hc
    (isCompact_closedBall (0:ℂ) B)
  rw [Measure.restrict_eq_self_of_ae_mem hh] at hg
  exact hg

theorem plane_log_uniform [IsFiniteMeasure μ] (h : PlanePower μ C α) (ha : 0 < α)
    (hb : ∀ᵐ x ∂μ, ‖x‖ ≤ B) : TendstoUniformly (smoothPlaneLog μ) (planeLog μ) (𝓝[>] 0) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε he
  have ht := (Frost.power_zero C ha).div_const α
  rw [zero_div] at ht
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds he)] with r hr hu z
  rw [dist_comm,Real.dist_eq]
  refine (plane_gain_cap h ha hb z hr).trans_lt ?_
  rw [← mul_div_assoc]
  exact hu

theorem plane_log_continuous [IsFiniteMeasure μ] (h : PlanePower μ C α) (ha : 0 < α)
    (hb : ∀ᵐ x ∂μ, ‖x‖ ≤ B) : Continuous (planeLog μ) := by
  apply (plane_log_uniform h ha hb).continuous
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact smooth_plane_continuous hb hr

theorem plane_data [IsFiniteMeasure μ] (h : PlanePower μ C α) (ha : 0 < α)
    (hb : ∀ᵐ x ∂μ, ‖x‖ ≤ B) (hl : LengthDiffuse μ) : SurfaceData μ := by
  exact ⟨inferInstance,⟨B,hb⟩,hl,plane_regular h ha hb,plane_log_continuous h ha hb⟩

end BandGap

end Directions
