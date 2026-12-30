module

public import Addenda.Limits.BandGapMinimaIntegral

/-!
# Measurability of regular points, real levels and the full set of global minima
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {p z w : ℂ} {r R A c e : ℝ} {K E S : Set ℂ}


theorem log_kernel_strong :
    StronglyMeasurable (Function.uncurry (fun p w : ℂ => Real.log ‖p-w‖)) := by
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry
  fun_prop

theorem plane_log_measurable (μ : Measure ℂ) [IsFiniteMeasure μ] :
    Measurable (planeLog μ) := by
  exact (log_kernel_strong.integral_prod_right (ν := μ)).measurable

theorem log_regular_measurable (μ : Measure ℂ) [IsFiniteMeasure μ] :
    MeasurableSet {p : ℂ | LogRegular μ p} := by
  have ha : Measurable (fun p : ℂ => μ {p}) := by
    have he (p : ℂ) : (Prod.mk p ⁻¹' Set.diagonal ℂ) = {p} := by
      ext w
      exact eq_comm
    simpa only [he] using
      (measurable_measure_prodMk_left (ν := μ) (measurableSet_diagonal (α := ℂ)))
  exact (measurableSet_eq_fun ha (measurable_const (a := 0))).inter
    (measurableSet_integrable (μ := μ) log_kernel_strong)

theorem minima_when_singular (h : ¬ LogRegular μ z) :
    globalMinimum μ p ↔ ¬ LogRegular μ p := by
  refine ⟨fun hm hp => h (all_regular_of_minimum hm hp z),fun hp w => ?_⟩
  rw [extended_eq_bot.mpr hp]
  exact bot_le

theorem global_minima_measurable (μ : Measure ℂ) [IsFiniteMeasure μ] :
    MeasurableSet {p : ℂ | globalMinimum μ p} := by
  by_cases hz : ∀ z, LogRegular μ z
  · by_cases hp : ∃ z, globalMinimum μ z
    · obtain ⟨z,hz'⟩ := hp
      have he (w : ℂ) : globalMinimum μ w ↔ planeLog μ w = planeLog μ z :=
        minimum_iff_level hz ((minimum_iff_plane hz).mp hz') ⟨z,rfl⟩
      simp only [he]
      exact measurableSet_eq_fun (plane_log_measurable μ) measurable_const
    push Not at hp
    simp [hp]
  push Not at hz
  obtain ⟨z,hz⟩ := hz
  simp only [minima_when_singular hz]
  exact (log_regular_measurable μ).compl

end BandGap

end Directions
