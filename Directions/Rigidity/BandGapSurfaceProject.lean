module

public import Directions.Rigidity.BandGapSurfacePower
public import Directions.Reduction.HarmonicViewHollow

/-!
# Every nonreal projection of a triple-dominated cloud has the intrinsic surface data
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


theorem plane_project_power [IsFiniteMeasure ρ] (hp : PlanePower ρ C α)
    (hv : v.im ≠ 0) : PlanePower (ρ.map (Plex.project v)) (C*(Frost.gain v)^α) α := by
  intro z r hr
  have hm : Measurable (Plex.project v) := by unfold Plex.project; fun_prop
  have hg := HarmonicView.positive_gain v
  let p := HarmonicView.undo v z
  have hs : Plex.project v ⁻¹' {w : ℂ | ‖z-w‖ < r} ⊆ {x : ℂ | ‖p-x‖ < Frost.gain v*r} := by
    intro x hx
    have h := Frost.gain_bound hv p x
    rw [norm_sub_rev,Frost.gap,show Plex.project v p = z from HarmonicView.undo_view hv z] at h
    exact h.trans_lt (mul_lt_mul_of_pos_left hx hg)
  rw [measureReal_def,Measure.map_apply hm (measurableSet_lt (by fun_prop) measurable_const)]
  refine (measureReal_mono (μ:=ρ) hs).trans ((hp p _ (mul_pos hg hr)).trans_eq ?_)
  rw [Real.mul_rpow hg.le hr.le,mul_assoc]

theorem projected_data [IsFiniteMeasure μ] (ha : 0 < α) (hb : ∀ᵐ z ∂μ, ‖z‖ ≤ B)
    (hp : ∀ z : ℂ, ∀ r : ℝ, 0 < r → μ.real (Metric.ball z r) ≤ C * (2*r)^α)
    (hz : ∀ᵐ z ∂μ, ZeroLineDensity μ z) (h : ρ ≤ μ + μ + μ) (hv : v.im ≠ 0) :
    SurfaceData (ρ.map (Plex.project v)) := by
  have := isFiniteMeasure_of_le _ h
  have := plane_power_diffuse (triple_power hp
    (show μ ≤ μ + μ + μ from (le_add_of_nonneg_right bot_le).trans
      (le_add_of_nonneg_right bot_le))) ha
  have hρ := triple_ac h
  have hd := length_diffuse_ac (length_diffuse_of_density hz) hρ
  exact plane_data (plane_project_power (triple_power hp h) hv) ha
    (plane_project_bound v (hρ.ae_le hb)) (length_project hd hv)

end BandGap

end Directions
