module

public import Directions.Rigidity.BandGapSurfaceData

/-!
# Power-bounded planar laws have everywhere regular logarithms and uniform cutoff error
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


theorem plane_power_diffuse [IsFiniteMeasure μ] (h : PlanePower μ C α) (ha : 0 < α) :
    NullSingletonClass μ := by
  refine ⟨fun z => ?_⟩
  have he := Frost.null_singleton (h z) ha
  rw [ae_iff] at he
  apply measure_mono_null _ he
  exact Set.singleton_subset_iff.mpr (by simp)

theorem plane_regular [IsFiniteMeasure μ] (h : PlanePower μ C α) (ha : 0 < α)
    (hb : ∀ᵐ x ∂μ, ‖x‖ ≤ B) (z : ℂ) : LogRegular μ z := by
  have := plane_power_diffuse h ha
  refine ⟨measure_singleton _,?_⟩
  have hd : Continuous (fun w : ℂ => ‖z-w‖) := by fun_prop
  have hi := Frost.cutoff_control hd.measurable (Frost.null_singleton (h z) ha) (h z) ha one_pos
  have hu := Frost.continuous_integrable hb (Frost.smooth_continuous hd one_pos)
  refine (hu.sub hi.1).congr (ae_of_all _ fun w => ?_)
  simp [Frost.smoothLog,Frost.cutoff]

theorem plane_gain_cap [IsFiniteMeasure μ] (h : PlanePower μ C α) (ha : 0 < α)
    (hb : ∀ᵐ x ∂μ, ‖x‖ ≤ B) (z : ℂ) (hr : 0 < r) :
    |diskGain μ z r| ≤ C * (r^α / α) := by
  have hz := plane_regular h ha hb z
  have hd : Continuous (fun w : ℂ => ‖z-w‖) := by fun_prop
  have hp := Frost.null_singleton (h z) ha
  obtain ⟨_,hi⟩ := Frost.cutoff_control hd.measurable hp (h z) ha hr
  have he : diskGain μ z r = ∫ w, Frost.cutoff r ‖z-w‖ ∂μ := by
    rw [diskGain,← integral_sub (log_max_integrable hz hr) hz.2]
    rfl
  have hn : 0 ≤ ∫ w, Frost.cutoff r ‖z-w‖ ∂μ :=
    integral_nonneg_of_ae (hp.mono fun _ hw => Frost.cutoff_nonneg hw)
  rw [he,abs_of_nonneg hn]
  exact hi

end BandGap

end Directions
