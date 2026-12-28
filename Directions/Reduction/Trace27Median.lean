module

public import Directions.Reduction.Trace27Endpoint

/-!
# The median condition obtained directly from a comparison of logarithmic potentials
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {γ : Measure ℝ} {L : ℝ}

/-- The quantity produced by integrating the limiting planar kernel along the
vertical coordinate. It is bounded for each shift even without a first moment. -/
def MinAtZero (γ : Measure ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ ∫ x, |x - t| - |x| ∂γ

theorem moving_slope [IsFiniteMeasure γ] (hz : γ {0} = 0) :
    Tendsto (fun t : ℝ => ∫ x, (|x - t| - |x|) / t ∂γ) (𝓝[≠] 0)
      (𝓝 (mass (γ.restrict (Iio 0)) - mass (γ.restrict (Ioi 0)))) := by
  let f := fun x : ℝ => (Iio (0 : ℝ)).indicator (1 : ℝ → ℝ) x -
    (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) x
  have he : ∫ x, f x ∂γ = mass (γ.restrict (Iio 0)) - mass (γ.restrict (Ioi 0)) := by
    have h1 : Integrable (1 : ℝ → ℝ) γ := integrable_const _
    dsimp [f]
    rw [MeasureTheory.integral_sub (h1.indicator measurableSet_Iio) (h1.indicator measurableSet_Ioi),
      integral_indicator_one measurableSet_Iio, integral_indicator_one measurableSet_Ioi,
      mass, mass, measureReal_restrict_apply_univ, measureReal_restrict_apply_univ]
  rw [← he]
  have hne : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := eventually_mem_nhdsWithin
  refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => (1 : ℝ)) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun t =>
      (show Continuous (fun x : ℝ => (|x - t| - |x|) / t) by fun_prop).aestronglyMeasurable
  · filter_upwards [hne] with t ht
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs, abs_div, div_le_one (abs_pos.mpr ht)]
    simpa only [show x - t - x = -t by ring, abs_neg] using
      abs_abs_sub_abs_le_abs_sub (x - t) x
  have hne' : ∀ᵐ x ∂γ, x ≠ 0 := by simpa only [ae_iff, not_not, ofPred_eq_eq_singleton] using hz
  filter_upwards [hne'] with x hx
  apply EventuallyEq.tendsto
  rcases lt_or_gt_of_ne hx with h|h
  · filter_upwards [hne, (eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds] with t ht hxt
    simp only [f, indicator_of_mem (show x ∈ Iio (0 : ℝ) from h),
      indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from not_lt.mpr h.le), Pi.one_apply,
      abs_of_neg (sub_neg.mpr hxt), abs_of_neg h]
    field_simp
    ring
  · filter_upwards [hne, (eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds] with t ht hxt
    simp only [f, indicator_of_mem (show x ∈ Ioi (0 : ℝ) from h),
      indicator_of_notMem (show x ∉ Iio (0 : ℝ) from not_lt.mpr h.le), Pi.one_apply,
      abs_of_pos (sub_pos.mpr hxt), abs_of_pos h]
    field_simp
    ring

/-- At this step no atom at zero suffices. Other atoms are allowed. -/
theorem median_balance [IsFiniteMeasure γ] (hz : γ {0} = 0) (hm : MinAtZero γ) :
    mass (γ.restrict (Ioi 0)) = mass (γ.restrict (Iio 0)) := by
  have h := moving_slope hz
  have hl : mass (γ.restrict (Iio 0)) - mass (γ.restrict (Ioi 0)) ≤ 0 := by
    apply le_of_tendsto (h.mono_left (nhdsLT_le_nhdsNE _))
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [integral_div]
    exact div_nonpos_of_nonneg_of_nonpos (hm t) (le_of_lt ht)
  have hr : 0 ≤ mass (γ.restrict (Iio 0)) - mass (γ.restrict (Ioi 0)) := by
    apply ge_of_tendsto (h.mono_left (nhdsGT_le_nhdsNE _))
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [integral_div]
    exact div_nonneg (hm t) (le_of_lt ht)
  linarith

theorem no_median_tests [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hd : 0 < radius γ) (hm : MinAtZero γ) (hl : L ≤ 3 / 2 * radius γ) :
    ¬IntervalTests L γ :=
  no_interval_tests hd (median_balance (measure_singleton _) hm) hl

end Trace
end Directions
