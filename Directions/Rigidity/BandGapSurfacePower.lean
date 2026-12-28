module

public import Directions.Rigidity.BandGapSurfaceContinuity

/-!
# Power estimates and compact essential bounds for all admissible weights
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


theorem triple_ac (h : ρ ≤ μ + μ + μ) : ρ ≪ μ := by
  have ha := Measure.absolutelyContinuous_refl μ
  exact (Measure.absolutelyContinuous_of_le h).trans ((ha.add_left ha).add_left ha)

theorem triple_power [IsFiniteMeasure μ]
    (hp : ∀ z : ℂ, ∀ r : ℝ, 0 < r → μ.real (Metric.ball z r) ≤ C * (2*r)^α)
    (h : ρ ≤ μ + μ + μ) : PlanePower ρ (3*C*2^α) α := by
  intro z r hr
  have hs : {w : ℂ | ‖z-w‖ < r} = Metric.ball z r := by
    ext w
    simp only [Set.mem_ofPred_eq,mem_ball,dist_eq_norm']
  rw [hs]
  have ht : ρ.real (Metric.ball z r) ≤ (μ + μ + μ).real (Metric.ball z r) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (h _)
  rw [measureReal_add_apply,measureReal_add_apply] at ht
  have hb := hp z r hr
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le] at hb
  linarith

theorem plane_project_bound (v : ℂ) (hb : ∀ᵐ x ∂ρ, ‖x‖ ≤ B) :
    ∀ᵐ y ∂ρ.map (Plex.project v), ‖y‖ ≤ B*‖v‖ + B := by
  have hm : Measurable (Plex.project v) := by unfold Plex.project; fun_prop
  apply (ae_map_iff hm.aemeasurable (measurableSet_le (by fun_prop) measurable_const)).mpr
  filter_upwards [hb] with x hx
  unfold Plex.project
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_right ((abs_re_le_norm x).trans hx) (norm_nonneg _))
    ((abs_im_le_norm x).trans hx)

end BandGap

end Directions
