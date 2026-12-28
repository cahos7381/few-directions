module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Translation continuity in real L¹
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

/-- Translation error in the real L¹ norm. -/
def shiftGap (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x, ‖f (x-t) - f x‖

theorem shiftGap_nonneg (f : ℝ → ℝ) (t : ℝ) : 0 ≤ shiftGap f t :=
  integral_nonneg fun _ => norm_nonneg _

theorem shiftGap_measurable {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (shiftGap f) := by
  have h : Measurable (Function.uncurry (fun t x : ℝ => ‖f (x-t)-f x‖)) :=
    ((hf.comp (measurable_snd.sub measurable_fst)).sub (hf.comp measurable_snd)).norm
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem shiftGap_le {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    shiftGap f t ≤ 2 * ∫ x, ‖f x‖ := by
  have ht := hf.comp_sub_right t
  calc
    _ ≤ ∫ x, ‖f (x-t)‖ + ‖f x‖ :=
      integral_mono (ht.sub' hf).norm (ht.norm.add hf.norm) fun _ => norm_sub_le _ _
    _ = _ := by
      rw [integral_add ht.norm hf.norm,integral_sub_right_eq_self (fun x => ‖f x‖) t,two_mul]

private theorem continuous_shiftGap {f : ℝ → ℝ} (hf : Continuous f) (hi : Integrable f) :
    Tendsto (shiftGap f) (𝓝 0) (𝓝 0) := by
  let F := fun t x : ℝ => ‖f (x-t) - f x‖ - ‖f (x-t)‖ + ‖f x‖
  have h₀ (t : ℝ) : shiftGap f t = ∫ x, F t x := by
    have ht := hi.comp_sub_right t
    have hu := (ht.sub' hi).norm
    dsimp only [F]
    rw [integral_add (hu.sub' ht.norm) hi.norm,integral_sub hu ht.norm,
      integral_sub_right_eq_self (fun x => ‖f x‖) t,sub_add_cancel]
    rfl
  have hm (t : ℝ) : AEStronglyMeasurable (F t) volume := by
    have : Continuous (F t) := by unfold F; fun_prop
    exact this.aestronglyMeasurable
  have hb (t x : ℝ) : ‖F t x‖ ≤ 2 * ‖f x‖ := by
    rw [Real.norm_eq_abs]
    unfold F
    have h := norm_sub_norm_le (f (x-t)) (f x)
    have h' := norm_sub_le (f (x-t)) (f x)
    rw [abs_of_nonneg (by linarith only [h] : 0 ≤ ‖f (x-t) - f x‖ - ‖f (x-t)‖ + ‖f x‖)]
    linarith only [h']
  have ht (x : ℝ) : Tendsto (fun t => F t x) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun t => F t x) := by unfold F; fun_prop
    simpa [F] using h.tendsto 0
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := F) (f := fun _ => (0:ℝ)) (fun x => 2 * ‖f x‖)
    (Eventually.of_forall hm) (Eventually.of_forall fun t => ae_of_all _ (hb t))
    (hi.norm.const_mul 2) (ae_of_all _ ht)
  simpa only [← h₀,integral_zero] using h

theorem shiftGap_comparison {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    shiftGap f t ≤ shiftGap g t + 2 * ∫ x, ‖f x - g x‖ := by
  have hd := hf.sub' hg
  have hi := ((hg.comp_sub_right t).sub' hg).norm
  have hj := ((hd.comp_sub_right t).sub' hd).norm
  refine le_trans ?_ (add_le_add_right (shiftGap_le hd t) (shiftGap g t))
  unfold shiftGap
  rw [← integral_add hi hj]
  apply integral_mono ((hf.comp_sub_right t).sub' hf).norm (hi.add hj)
  intro x
  change ‖f (x-t)-f x‖ ≤ ‖g (x-t)-g x‖ + ‖(f (x-t)-g (x-t)) - (f x-g x)‖
  refine le_trans ?_ (norm_add_le _ _)
  exact le_of_eq (congrArg norm (by ring))

theorem shiftGap_tendsto {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (shiftGap f) (𝓝 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g,_,h₀,hg,ig⟩ := hf.exists_hasCompactSupport_integral_sub_le
    (show 0 < ε/4 by positivity)
  have h₁ := Metric.tendsto_nhds.mp (continuous_shiftGap hg ig) (ε/2)
    (by positivity)
  filter_upwards [h₁] with t ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (shiftGap_nonneg _ _)] at ht ⊢
  linarith only [ht, h₀,shiftGap_comparison hf ig t]

end Directions.Mantle
