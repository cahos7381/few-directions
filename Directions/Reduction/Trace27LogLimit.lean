module

public import Directions.Reduction.Trace27LogLayer

/-!
# The anisotropic gain converges to the mean absolute displacement
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {γ : Measure ℝ} {s b a h z M C R : ℝ}

theorem gain_level_limit (ho : NoCenterLines ρ)
    (ht : Tendsto (fun h => h⁻¹ * coneMass ρ s 0 a h) (𝓝[>] 0) (𝓝 M))
    (hz : 0 < z) :
    Tendsto (fun h => h⁻¹ * ρ.real {p | z < gain s a h p}) (𝓝[>] 0)
      (𝓝 (logWidth z * M)) := by
  have hp := logWidth_pos hz
  apply ((ht.comp (pos_magnify hp)).const_mul (logWidth z)).congr'
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  rw [gain_levels ho hz hh]
  simp only [Function.comp_apply,mul_inv_rev]
  field_simp

theorem gain_limit [IsFiniteMeasure ρ] (ho : NoCenterLines ρ)
    (ht : Tendsto (fun h => h⁻¹ * coneMass ρ s 0 a h) (𝓝[>] 0) (𝓝 M)) :
    Tendsto (fun h => h⁻¹ * ∫ p,gain s a h p ∂ρ) (𝓝[>] 0)
      (𝓝 (logScale * M)) := by
  obtain ⟨C,_,hc⟩ := cone_control ht
  let F := fun h z => h⁻¹ * ρ.real {p | z < gain s a h p}
  have hlim : Tendsto (fun h => ∫ z in Ioi (0:ℝ), F h z) (𝓝[>] 0)
      (𝓝 (∫ z in Ioi (0:ℝ),logWidth z * M)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (Integrable.const_mul logWidth_int C) ?_
    · exact Eventually.of_forall fun h =>
        (measurable_const.mul (level_measurable ρ (gain s a h))).aestronglyMeasurable
    · filter_upwards [eventually_mem_nhdsWithin] with h hh
      change 0 < h at hh
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ F h z from
        mul_nonneg (by positivity) measureReal_nonneg)]
      apply (mul_le_mul_of_nonneg_left (gain_control ho hc hh hz)
        (inv_nonneg.mpr hh.le)).trans_eq
      field_simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      exact gain_level_limit ho ht hz
  rw [integral_mul_const] at hlim
  apply hlim.congr'
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  have he := (gain_integrable ho hc hh).integral_eq_integral_meas_lt
    (ae_of_all _ (gain_nn s a h))
  rw [he,← integral_const_mul]

/-- The potential comparison supplied by a common minimum in every invertible
linear coordinate system. A factor of 1/2 cancels on both sides. -/
def logDistanceSq (s a h : ℝ) (p : ℝ × ℝ) :=
  Real.log ((intercept s p)^2 + (h*(p.1-a))^2)

def ScaledMinimum (ρ : Measure (ℝ × ℝ)) (s : ℝ) : Prop :=
  ∀ a h : ℝ, 0 < h →
    0 ≤ ∫ p,logDistanceSq s a h p - logDistanceSq s 0 h p ∂ρ

theorem gain_eq_distance {p : ℝ × ℝ} (hp : intercept s p ≠ 0) (a h : ℝ) :
    gain s a h p = logDistanceSq s a h p - Real.log ((intercept s p)^2) := by
  have hn : 0 < intercept s p ^ 2 := sq_pos_of_ne_zero hp
  unfold gain logDistanceSq
  rw [← Real.log_div (by positivity) hn.ne',div_pow,add_div,div_self hn.ne']

theorem gain_diff (ho : NoCenterLines ρ) (s a h : ℝ) :
    (fun p => logDistanceSq s a h p - logDistanceSq s 0 h p) =ᵐ[ρ]
      (fun p => gain s a h p - gain s 0 h p) := by
  filter_upwards [ho.intercept_ne s] with p hp
  rw [gain_eq_distance hp,gain_eq_distance hp]
  ring

theorem scaled_minimum_median [IsFiniteMeasure ρ] [IsFiniteMeasure γ]
    (ho : NoCenterLines ρ) (hs : OrdinarySlice ρ s 0 γ)
    (hp : HorizontalBound ρ R) (hm : ScaledMinimum ρ s) : MinAtZero γ := by
  have hg := ordinary_box hs hp
  intro a
  have ht := cone_limit hs hp hg a
  have hz := cone_limit hs hp hg 0
  obtain ⟨C,_,hc⟩ := cone_control ht
  obtain ⟨D,_,hd⟩ := cone_control hz
  have hu := (gain_limit ho ht).sub (gain_limit ho hz)
  have hh : 0 ≤ logScale * (2 * ∫ x,|x-a| ∂γ) - logScale * (2 * ∫ x,|x-0| ∂γ) := by
    apply ge_of_tendsto hu
    filter_upwards [eventually_mem_nhdsWithin] with h he
    change 0 < h at he
    have hw := hm a h he
    rw [integral_congr_ae (gain_diff ho s a h),
      integral_sub (gain_integrable ho hc he) (gain_integrable ho hd he)] at hw
    rw [← mul_sub]
    exact mul_nonneg (by positivity) hw
  have h₁ : Integrable (fun x => |x-a|) γ := (hg.coord.sub (integrable_const _)).abs
  have h₂ : Integrable (fun x => |x|) γ := hg.coord.abs
  rw [integral_sub h₁ h₂]
  simp only [sub_zero] at hh
  apply nonneg_of_mul_nonneg_right _ logScale_pos
  linarith only [hh]

end Trace
end Directions
