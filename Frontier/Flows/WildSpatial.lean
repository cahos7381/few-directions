/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildSwap

/-!
# Sublinear displacement of remote particles during one column
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem sublinear_term {T : Ω → Ω} {f : Ω → ℝ} (ht : MeasurePreserving T μ μ)
    (hm : Measurable f) (hi : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => f (T^[n] ω)/(n:ℝ)) atTop (𝓝 0) := by
  have ha := Truncation.averages ht hm hi
  filter_upwards [ha,ht.quasiMeasurePreserving.ae ha] with ω h₁ h₂
  rw [Truncation.fixed] at h₂
  have h₃ : Tendsto (fun n : ℕ => f ω/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₄ := (h₃.add h₂).sub h₁
  rw [zero_add, sub_self] at h₄
  apply h₄.congr'
  filter_upwards with n
  have he := congrFun ((birkhoffSum_succ T f n).symm.trans (birkhoffSum_succ' T f n)) ω
  simp only [Pi.add_apply,Function.comp_apply] at he
  simp only [birkhoffAverage, smul_eq_mul,div_eq_mul_inv]
  linear_combination -(n:ℝ)⁻¹ * he

namespace Flow

variable {P : Flow Ω}

theorem Stationary.sublinear (ht : P.Stationary μ) (hi : Integrable P.stepSize μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun i : ℤ => P.stepSize (P.space.move i ω)/(i:ℝ)) cofinite (𝓝 0) := by
  filter_upwards [sublinear_term (ht.space 1) ht.measurable_step hi,
    sublinear_term (ht.space (-1)) ht.measurable_step hi] with ω h₁ h₂
  apply Rank.Flow.integer_limit
  · simpa only [P.space.nat_move, Axis.pos, Int.cast_natCast] using h₁
  simpa only [P.space.neg_move,Axis.neg,Int.cast_neg,Int.cast_natCast,div_neg,neg_zero] using h₂.neg

theorem Stationary.remote (ht : P.Stationary μ) (hi : Integrable P.stepSize μ) :
    ∀ᵐ ω ∂μ, ∀ᶠ i : ℤ in cofinite, |P.rank ω 1 i - i| * 2 ≤ |i| := by
  filter_upwards [ht.sublinear hi] with ω hw
  have hh := hw.abs.eventually (eventually_lt_nhds (show |(0:ℝ)| < 1/2 by norm_num))
  filter_upwards [hh,show ∀ᶠ i : ℤ in cofinite, i ≠ 0 from
    eventually_cofinite.mpr (by simp)] with i he hn
  have hp : 0 < |(i:ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  rw [stepSize,P.spatial,zero_add,abs_div,div_lt_iff₀ hp] at he
  exact_mod_cast (show |((P.rank ω 1 i-i:ℤ):ℝ)| * 2 ≤ |(i:ℝ)| by linarith)

end Flow

end Directions.BandGap.Lift.Rank.Wild
