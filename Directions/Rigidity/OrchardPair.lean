module

public import Directions.Rigidity.OrchardMass

/-!
# Absolute logarithmic pair integrability from cloud estimates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Orchard

open Filter MeasureTheory Set Mantle
open scoped Classical Topology
variable {Q R S : ℕ → Finset ℂ} {μ ν ρ Λ : Measure ℂ}
    {C α B β b c : ℝ} {x v : ℂ} {A D f g : ℂ → ℝ}
    {W Y : Set ℂ} {F : ℂ → ℂ}


open Frost HarmonicView Plex

theorem abs_log {t : ℝ} (ht : 0≤t) :
    ‖Real.log t‖ = 2*Real.log (max 1 t) - Real.log t := by
  rw [Real.norm_eq_abs]
  rcases le_total t 1 with h|h
  · rw [max_eq_left h,Real.log_one,abs_of_nonpos (Real.log_nonpos ht h)]
    ring
  rw [max_eq_right h,abs_of_nonneg (Real.log_nonneg h)]
  ring

variable [IsFiniteMeasure μ]

theorem pair_integrable (h : Cloud atTop Q R μ C α B) (hv : v.im≠0) :
    Integrable (Function.uncurry (logDistance (project v))) (μ.prod μ) := by
  apply (integrable_prod_iff (logDistance_measurable v).aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun x => view_log h hv x),?_⟩
  have he : (fun x => ∫ y, ‖logDistance (project v) x y‖ ∂μ) =
      (fun x => 2 * (∫ y, smoothLog 1 (gap v x) y ∂μ) - U μ v x) := by
    funext x
    have hi := continuous_integrable h.compact (smooth_continuous (gap_left v x) one_pos)
    change (∫ y, ‖Real.log (gap v x y)‖ ∂μ) =
      2*(∫ y, smoothLog 1 (gap v x) y ∂μ) - ∫ y, Real.log (gap v x y) ∂μ
    rw [← integral_const_mul,← integral_sub (hi.const_mul _) (view_log h hv _)]
    exact integral_congr_ae (ae_of_all _ (fun y => abs_log (norm_nonneg _)))
  have hg : Continuous (Function.uncurry (gap v)) := by
    unfold Function.uncurry gap project
    fun_prop
  change Integrable (fun x => ∫ y, ‖logDistance (project v) x y‖ ∂μ) μ
  rw [he]
  exact continuous_integrable h.compact ((continuous_const.mul
    (h.continuous_integral (log_kernel_continuous hg one_pos))).sub (h.continuous_at_view hv))

theorem point_law (h : Cloud atTop Q R μ C α B) (hb : 0<B) : PointLaw μ B := by
  refine ⟨hb,h.compact,?_,?_⟩
  · refine (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun continuous_fst
      continuous_snd).measurableSet).mpr ?_
    exact ae_of_all _ (fun x => (avoids_eye h x).mono fun _ hy => Ne.symm hy)
  have he : logDistance id = logDistance (project (liftZ 0 1)) := by
    funext x y
    simp only [logDistance,norm_base_pair,id_eq]
  rw [he]
  exact pair_integrable h (by simp [liftZ])

end Orchard

end Directions
