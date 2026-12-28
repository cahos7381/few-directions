module

public import Directions.Reduction.Mantle27Translation
public import Directions.Reduction.Mantle27Smear

/-!
# Strong approximation by the real logarithm profile
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {h : ℝ} {f : ℝ → ℝ}

theorem profile_shiftGap_tendsto (hf : Measurable f) (hi : Integrable f) :
    Tendsto (fun h => ∫ t, profile t * shiftGap f (h*t)) (𝓝 (0:ℝ)) (𝓝 0) := by
  let F := fun h t : ℝ => profile t * shiftGap f (h*t)
  have hm (h : ℝ) : AEStronglyMeasurable (F h) volume :=
    (profile_measurable.mul ((shiftGap_measurable hf).comp
      (measurable_const.mul measurable_id'))).aestronglyMeasurable
  have hb (h t : ℝ) : ‖F h t‖ ≤ profile t * (2 * ∫ x, ‖f x‖) := by
    unfold F
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (profile_nonneg _) (shiftGap_nonneg _ _))]
    exact mul_le_mul_of_nonneg_left (shiftGap_le hi _) (profile_nonneg _)
  have ht (t : ℝ) : Tendsto (fun h => F h t) (𝓝 0) (𝓝 0) := by
    have hh : Tendsto (fun h : ℝ => h*t) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun h : ℝ => h*t) by fun_prop).tendsto (0:ℝ)
    simpa [F,Function.comp_def] using ((shiftGap_tendsto hi).comp hh).const_mul (profile t)
  have hj := tendsto_integral_filter_of_dominated_convergence
    (F := F) (f := fun _ => (0:ℝ)) (fun t => profile t * (2 * ∫ x, ‖f x‖))
    (Eventually.of_forall hm) (Eventually.of_forall fun h => ae_of_all _ (hb h))
    (profile_integrable.mul_const _) (ae_of_all _ ht)
  simpa only [F,integral_zero] using hj

private def deviation (h : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) :=
  profile p.2 * (f (p.1 - h*p.2) - f p.1)

private theorem deviation_abs (h : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    (∫ x, ‖deviation h f (x,t)‖) = profile t * shiftGap f (h*t) := by
  simp only [deviation,norm_mul,integral_const_mul,shiftGap]
  rw [Real.norm_eq_abs (profile t),abs_of_nonneg (profile_nonneg _)]

private theorem deviation_integrable (h : ℝ) (hf : Measurable f) (hi : Integrable f) :
    Integrable (deviation h f) (volume.prod volume) := by
  have hm : Measurable (deviation h f) :=
    (profile_measurable.comp measurable_snd).mul
      ((hf.comp (measurable_fst.sub (measurable_const.mul measurable_snd))).sub
        (hf.comp measurable_fst))
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact ae_of_all _ fun t =>
      ((hi.comp_sub_right (h*t)).sub' hi).const_mul (profile t)
  simp_rw [deviation_abs]
  refine profile_integrable.mul_bdd
    ((shiftGap_measurable hf).comp (measurable_const.mul measurable_id')).aestronglyMeasurable
    (c := 2 * ∫ x, ‖f x‖) (ae_of_all _ ?_)
  intro t
  change ‖shiftGap f (h*t)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (shiftGap_nonneg _ _)]
  exact shiftGap_le hi _

theorem smear_error (hh : 0 < h) (hf : Measurable f) (hi : Integrable f) :
    (∫ x, |smear volume h f x - profileMass * f x|) ≤
      ∫ t, profile t * shiftGap f (h*t) := by
  have ik := deviation_integrable h hf hi
  have he : ∀ᵐ x : ℝ, smear volume h f x - profileMass * f x =
      ∫ t, deviation h f (x,t) := by
    filter_upwards [ik.prod_right_ae] with x hx
    have ht := profile_integrable.mul_const (f x)
    have h₀ : Integrable (fun t => profile t * f (x-h*t)) := by
      convert hx.add ht using 1
      ext t
      simp [deviation,mul_sub]
    rw [smear_volume hh,show profileMass * f x = _ from (integral_mul_const (f x) profile).symm,
      ← integral_sub h₀ ht]
    simp only [deviation,mul_sub]
  calc
    _ ≤ ∫ x, ∫ t, ‖deviation h f (x,t)‖ := by
      apply integral_mono_ae ((smear_integrable hh hf hi).sub' (hi.const_mul profileMass)).abs
        ik.norm.integral_prod_left
      filter_upwards [he] with x hx
      rw [hx,← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    _ = ∫ p, ‖deviation h f p‖ ∂volume.prod volume := (integral_prod _ ik.norm).symm
    _ = _ := by
      rw [integral_prod_symm _ ik.norm]
      simp only [deviation_abs]

theorem smear_tendsto (hf : Measurable f) (hi : Integrable f) :
    Tendsto (fun h => ∫ x, |smear volume h f x - profileMass * f x|) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((profile_shiftGap_tendsto hf hi).mono_left nhdsWithin_le_nhds)
  · exact Eventually.of_forall fun h => integral_nonneg fun _ => abs_nonneg _
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact smear_error hh hf hi

/-- Normalized smoothing on the absolutely continuous part. -/
def mollify (f : ℝ → ℝ) (h x : ℝ) := profileMass⁻¹ * smear volume h f x

theorem mollify_integrable (hh : 0 < h) (hf : Measurable f) (hi : Integrable f) :
    Integrable (mollify f h) := (smear_integrable hh hf hi).const_mul _

theorem mollify_tendsto (hf : Measurable f) (hi : Integrable f) :
    Tendsto (fun h => ∫ x, |mollify f h x - f x|) (𝓝[>] 0) (𝓝 0) := by
  have ht := (smear_tendsto hf hi).const_mul profileMass⁻¹
  rw [mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun t => ?_)
  rw [← integral_const_mul]
  congr 1
  ext x
  unfold mollify
  rw [← abs_of_pos (inv_pos.mpr profileMass_pos),← abs_mul,mul_sub,
    inv_mul_cancel_left₀ profileMass_pos.ne',abs_of_pos (inv_pos.mpr profileMass_pos)]

end Directions.Mantle
