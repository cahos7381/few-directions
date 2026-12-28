module

public import Directions.Rigidity.Mantle27Witness
public import Directions.Reduction.Mantle27FieldSlope

/-!
# The boundary submean from nonreal witness limits
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Metric Complex Real MeromorphicOn
open scoped ComplexConjugate

variable {c z w : ℂ} {R : ℝ} {g : ℂ → ℂ}

variable {s : ℝ} {H : ℝ → ℝ} {G : ℂ → ℝ} {A : ℝ}

theorem arc_limit (hr : 0 < R) (hi : Integrable H turn) :
    Tendsto (fun w => ∫ θ, arcWeight c w R θ * H θ ∂turn) (𝓝 c)
      (𝓝 (∫ θ, H θ ∂turn)) := by
  have hh : ∀ᶠ w in 𝓝 c, ‖w-c‖ ≤ R/2 := by
    filter_upwards [Metric.closedBall_mem_nhds c (half_pos hr)] with w hw
    exact mem_closedBall_iff_norm.mp hw
  refine tendsto_integral_filter_of_dominated_convergence (fun θ => 4 * ‖H θ‖)
    (hh.mono (fun _ hw => (turn_product_int hr hw hi).aestronglyMeasurable))
    ?_ (hi.norm.const_mul 4) ?_
  · filter_upwards [hh] with w hw
    refine ae_of_all _ fun θ => ?_
    have h := turn_weight hr hw θ
    rw [norm_mul,Real.norm_eq_abs (arcWeight _ _ _ _),abs_of_nonneg h.1]
    exact mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)
  refine ae_of_all _ fun θ => ?_
  simpa only [one_mul,arcWeight] using
    (poisson_center (circleMap_mem_sphere c hr.le θ) hr).mul_const (H θ)

theorem liftZ_limit (s : ℝ) :
    Tendsto (liftZ s) (𝓝[>] 0) (𝓝 (s:ℂ)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds
  have ht : Continuous (liftZ s) := by unfold liftZ; fun_prop
  simpa [liftZ] using ht.tendsto 0

theorem liftZ_distance (s h : ℝ) : ‖liftZ s h-(s:ℂ)‖ = |h| := by
  simp [liftZ]

/-- A circle is tested using witness determinants chosen at nonreal centers.
No assumption on convergence on the real axis or on a subharmonic extension. -/
theorem boundary_arc (hr : 0 < R)
    (hi : Integrable (fun θ => G (circleMap s R θ)) turn)
    (ha : Tendsto (fun h => G (liftZ s h)) (𝓝[>] 0) (𝓝 A))
    (hw : ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ a f B,
      Witness s (liftZ s h) R a f B (fun θ => G (circleMap s R θ)) (G (liftZ s h))) :
    2*π*A ≤ ∫ θ, G (circleMap s R θ) ∂turn := by
  apply le_of_tendsto_of_tendsto (ha.const_mul (2*π))
    ((arc_limit hr hi).comp (liftZ_limit s))
  filter_upwards [hw,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (half_pos hr))] with h h₀ hh hh'
  obtain ⟨_,_,_,hf⟩ := h₀
  exact hf.limit hr (by rw [liftZ_distance,abs_of_pos hh]; exact le_of_lt hh') hi

end Directions.Mantle
