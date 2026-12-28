module

public import Directions.Rigidity.Mantle27ProjectLog

/-!
# Uniform logarithmic estimates away from the real axis
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


open Plex Real
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} [IsFiniteMeasure σ]
  {s h L B : ℝ} {p q z : ℂ}

variable {w : ℂ}

theorem chart_delta (z w p q : ℂ) :
    ‖(project z p - project z q)-(project w p - project w q)‖ =
      |p.re-q.re| * ‖z-w‖ := by
  have he : (project z p - project z q)-(project w p - project w q) =
      ((p.re-q.re : ℝ):ℂ) * (z-w) := by
    simp only [project,Complex.ofReal_sub]
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]

theorem chart_vertical_bound (z p q : ℂ) :
    |p.re-q.re| * |z.im| ≤ ‖project z p-project z q‖ := by
  rw [← abs_mul]
  have he : (p.re-q.re)*z.im = (project z p-project z q).im := by
    simp [project,sub_mul]
  rw [he]
  exact Complex.abs_im_le_norm _

theorem chart_log_upper (hz : z.im ≠ 0) (hw : w.im ≠ 0) (p q : ℂ) :
    logDistance (project z) p q - logDistance (project w) p q ≤ ‖z-w‖ / |w.im| := by
  by_cases hp : p = q
  · simp only [hp,logDistance,sub_self]
    positivity
  have h₁ := norm_pos_iff.mpr (sub_ne_zero.mpr ((Plex.injective hz).ne hp))
  have h₂ := norm_pos_iff.mpr (sub_ne_zero.mpr ((Plex.injective hw).ne hp))
  rw [logDistance,logDistance,← log_div h₁.ne' h₂.ne']
  apply le_trans (log_le_sub_one_of_pos (div_pos h₁ h₂))
  rw [sub_le_iff_le_add,div_le_iff₀ h₂,add_mul,one_mul,← sub_le_iff_le_add]
  apply le_trans (norm_sub_norm_le _ _)
  rw [chart_delta,div_mul_eq_mul_div,le_div_iff₀ (abs_pos.mpr hw),mul_right_comm,mul_comm _ ‖z-w‖]
  exact mul_le_mul_of_nonneg_left (chart_vertical_bound _ _ _) (norm_nonneg _)

theorem chart_log_bound (hh : 0 < h) (hz : h ≤ |z.im|) (hw : h ≤ |w.im|) (p q : ℂ) :
    ‖logDistance (project z) p q - logDistance (project w) p q‖ ≤ ‖z-w‖/h := by
  have hz' := abs_pos.mp (hh.trans_le hz)
  have hw' := abs_pos.mp (hh.trans_le hw)
  rw [Real.norm_eq_abs,abs_le,neg_le,neg_sub]
  constructor
  · rw [norm_sub_rev z w]
    exact (chart_log_upper hw' hz' _ _).trans (div_le_div_of_nonneg_left (norm_nonneg _) hh hz)
  exact (chart_log_upper hz' hw' _ _).trans (div_le_div_of_nonneg_left (norm_nonneg _) hh hw)

theorem logDistance_measurable (z : ℂ) : Measurable (Function.uncurry (logDistance (project z))) := by
  unfold Function.uncurry logDistance project
  fun_prop

theorem PointLaw.nonreal_log (hp : PointLaw μ B) (hz : z.im ≠ 0) :
    Integrable (Function.uncurry (logDistance (project z))) (μ.prod μ) := by
  let a := min |z.im| 1
  have ha : 0 < a := lt_min (abs_pos.mpr hz) zero_lt_one
  have hb : a ≤ |Complex.I.im| := by simp [a]
  have hi : Integrable (Function.uncurry (logDistance (project Complex.I))) (μ.prod μ) := by
    apply hp.log.congr
    apply ae_of_all
    rintro ⟨p,q⟩
    simp only [Function.uncurry_apply_pair,logDistance,id_eq,base_projection,
      ← mul_sub,norm_mul,Complex.norm_I,one_mul]
  have hd : Integrable (fun p : ℂ × ℂ => logDistance (project z) p.1 p.2 -
      logDistance (project Complex.I) p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound ((logDistance_measurable z).sub
      (logDistance_measurable Complex.I)).aestronglyMeasurable _
      (ae_of_all _ fun p => chart_log_bound ha (min_le_left _ _) hb _ _)
  exact (hd.add hi).congr (ae_of_all _ fun _ => sub_add_cancel _ _)

end Directions.Mantle
