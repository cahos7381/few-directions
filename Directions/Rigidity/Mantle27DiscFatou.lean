module

public import Directions.Rigidity.Mantle27DiscFloor

/-!
# A uniform lower probe bound rules out point masses and infinite logarithmic defects
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


namespace Disc

open Real Metric
variable {μ ν ρ : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  {B r t R c C e : ℝ} {z w a : ℂ} {F : ℂ → ℂ} {K D : Set ℂ} {u g : ℂ → ℝ}

def loss (z : ℂ) (n : ℕ) (w : ℂ) :=
  ENNReal.ofReal (clipped 1 z w - clipped (scale n) z w)

def fullLoss (z w : ℂ) :=
  if z = w then (⊤ : ENNReal) else ENNReal.ofReal (Frost.cutoff 1 ‖z-w‖)

theorem loss_measurable (z : ℂ) (n : ℕ) : Measurable (loss z n) := by
  unfold loss clipped
  fun_prop

theorem fullLoss_measurable (z : ℂ) : Measurable (fullLoss z) := by
  unfold fullLoss Frost.cutoff
  exact Measurable.ite (measurableSet_eq_fun measurable_const measurable_id) measurable_const
    (by fun_prop)

theorem loss_limit (z w : ℂ) : Tendsto (fun n => loss z n w) atTop (𝓝 (fullLoss z w)) := by
  by_cases hz : z = w
  · subst w
    have hs : Tendsto scale atTop (𝓝[>] (0:ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨scale_zero,Eventually.of_forall scale_pos⟩
    have hh := ENNReal.tendsto_ofReal_atTop.comp (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hs))
    rw [fullLoss,ite_eq_left rfl]
    refine hh.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply,loss,clipped,sub_self,norm_zero,max_eq_left zero_le_one,
      max_eq_left (scale_pos n).le,log_one,zero_sub]
  rw [fullLoss,ite_eq_right hz]
  apply tendsto_const_nhds.congr'
  filter_upwards [scale_zero.eventually (gt_mem_nhds
    (norm_pos_iff.mpr (sub_ne_zero.mpr hz)))] with n hn
  rw [loss,clipped,clipped,max_eq_right hn.le]
  rfl

theorem BoundedMass.loss_le (h : BoundedMass ν) (hz : ∀ r : ℝ, 0 < r → e ≤ probe r ν z) :
    (∫⁻ w, fullLoss z w ∂ν) ≤ ENNReal.ofReal (probe 1 ν z - e) := by
  have h₀ (n : ℕ) : (∫⁻ w, loss z n w ∂ν) ≤ ENNReal.ofReal (probe 1 ν z-e) := by
    have hi : Integrable (fun w => clipped 1 z w - clipped (scale n) z w) ν :=
      (h.clipped_int zero_lt_one z).sub (h.clipped_int (scale_pos n) z)
    have hp : 0 ≤ᵐ[ν] (fun w => clipped 1 z w - clipped (scale n) z w) :=
      ae_of_all _ fun w => sub_nonneg.mpr (clipped_mono (scale_pos n) (scale_le n) z w)
    unfold loss
    rw [← ofReal_integral_eq_lintegral_ofReal hi hp,
      integral_sub (h.clipped_int zero_lt_one z) (h.clipped_int (scale_pos n) z)]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hz _ (scale_pos n)) _)
  have hf := lintegral_liminf_le (μ := ν) (u := atTop) (loss_measurable z)
  simp_rw [(loss_limit z _).liminf_eq] at hf
  exact hf.trans (liminf_le_of_frequently_le (Eventually.of_forall h₀).frequently)

end Disc

end Directions.Mantle
