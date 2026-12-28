module

public import Directions.Rigidity.Mantle27Jensen

/-!
# The real angular averaging measure and nonvanishing on circles
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Metric Complex Real MeromorphicOn
open scoped ComplexConjugate

variable {c z w : ℂ} {R : ℝ} {g : ℂ → ℂ}

abbrev turn : Measure ℝ := volume.restrict (Ioc 0 (2*π))

theorem turn_real : turn.real univ = 2*π := by
  rw [measureReal_def,turn,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal two_pi_pos.le]

theorem turn_integrable {F : ℂ → ℝ} :
    CircleIntegrable F c R ↔ Integrable (fun θ => F (circleMap c R θ)) turn := by
  rw [circleIntegrable_def,intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le]
  rfl

theorem turn_average (F : ℂ → ℝ) (c : ℂ) (R : ℝ) :
    circleAverage F c R = (2*π)⁻¹ * ∫ θ, F (circleMap c R θ) ∂turn := by
  rw [circleAverage_def,intervalIntegral.integral_of_le two_pi_pos.le,smul_eq_mul]

theorem turn_sine : ∀ᵐ θ ∂turn, Real.sin θ ≠ 0 := by
  have ha : AnalyticOnNhd ℝ Real.sin univ := fun _ _ => Real.analyticAt_sin
  have h := ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ
  have hn : ¬EqOn Real.sin 0 univ := fun h₀ => by
    have := h₀ (mem_univ (π/2))
    simp at this
  exact (h.resolve_left hn).filter_mono ((ae_restrict_le_codiscreteWithin
    measurableSet_Ioc).trans (codiscreteWithin_mono (subset_univ _)))

theorem turn_log_sine : Integrable (fun θ => Real.log |Real.sin θ|) turn := by
  have ha : MeromorphicOn Real.sin (uIcc 0 (2*π)) :=
    fun _ _ => Real.analyticAt_sin.meromorphicAt
  have hh := (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).mp
    ha.intervalIntegrable_log_norm
  simp only [Real.norm_eq_abs] at hh
  exact hh

theorem turn_nonzero (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hw : w ∈ ball c R) (hn : g w ≠ 0) :
    ∀ᵐ θ ∂turn, g (circleMap c R θ) ≠ 0 := by
  have hr := pos_of_mem_ball hw
  have he := (hg.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (isConnected_closedBall hr.le).isPreconnected).resolve_left
      (fun h => hn (h (ball_subset_closedBall hw)))
  have hs : sphere c |R| ⊆ closedBall c R := by
    rw [abs_of_pos hr]
    exact sphere_subset_closedBall
  have hz := he.filter_mono (codiscreteWithin_mono hs)
  apply ae_restrict_le_codiscreteWithin measurableSet_Ioc
  exact codiscreteWithin_mono (subset_univ _) (circleMap_preimage_codiscrete hr.ne' hz)

theorem turn_log_norm (hg : AnalyticOnNhd ℂ g (closedBall c R)) (hr : 0 < R) :
    Integrable (fun θ => Real.log ‖g (circleMap c R θ)‖) turn :=
  turn_integrable.mp ((hg.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm_of_nonneg hr.le)

theorem turn_poisson_measurable (c w : ℂ) (R : ℝ) :
    Measurable (fun θ => poissonKernel c w (circleMap c R θ)) := by
  simp only [poissonKernel_def]
  fun_prop

end Directions.Mantle
