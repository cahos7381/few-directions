/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildOrigin

/-!
# Maximal control of the discarded part of an integrable rank step
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Truncation
variable {X : Type*} {f : X → ℝ} {T : X → X}

def keep (f : X → ℝ) (L : ℕ) (x : X) : ℝ := if |f x| ≤ L then f x else 0

def loss (f : X → ℝ) (L : ℕ) (x : X) : ℝ := if |f x| ≤ L then 0 else |f x|

theorem bound (f : X → ℝ) (L : ℕ) (x : X) : |keep f L x| ≤ L := by
  unfold keep
  split
  · assumption
  simp

theorem loss_bound (f : X → ℝ) (L : ℕ) (x : X) : 0 ≤ loss f L x ∧ loss f L x ≤ |f x| := by
  unfold loss
  split <;> simp [abs_nonneg]

theorem diff (f : X → ℝ) {L M : ℕ} (h : L ≤ M) (x : X) :
    |(f - keep f M) x| ≤ loss f L x := by
  simp only [Pi.sub_apply, keep]
  split
  · simpa using (loss_bound f L x).1
  next hn =>
    have h' : ¬ |f x| ≤ L := fun hg => hn (hg.trans (Nat.cast_le.mpr h))
    simp [loss, h']

theorem excess {ε : ℝ} (he : 0 < ε) {x : X} {L M n : ℕ} (h : L ≤ M)
    (hv : ε < |birkhoffAverage ℝ T f n x - birkhoffAverage ℝ T (keep f M) n x|) :
    0 < birkhoffSumSup T (loss f L - fun _ => ε) x := by
  rw [← birkhoffAverage_sub_apply, birkhoffAverage, smul_eq_mul, abs_mul] at hv
  have hn : 0 < (n : ℝ) := by
    by_cases h0 : n = 0
    · simp [h0] at hv
      exact (he.not_gt hv).elim
    exact_mod_cast Nat.pos_of_ne_zero h0
  rw [abs_of_pos (inv_pos.mpr hn), lt_inv_mul_iff₀ hn, birkhoffSum] at hv
  rw [birkhoffSumSup, lt_iSup_iff]
  refine ⟨n, EReal.coe_pos.mpr ?_⟩
  rw [birkhoffSum_sub_apply, sub_pos]
  simp only [birkhoffSum, sum_const, card_range, nsmul_eq_mul]
  exact hv.trans_le ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => diff f h _))

variable [MeasurableSpace X] {μ : Measure X}

theorem measurable_keep (hm : Measurable f) (L : ℕ) : Measurable (keep f L) :=
  hm.ite (measurableSet_le (continuous_abs.measurable.comp hm) measurable_const) measurable_const

theorem measurable_loss (hm : Measurable f) (L : ℕ) : Measurable (loss f L) :=
  measurable_const.ite (measurableSet_le (continuous_abs.measurable.comp hm) measurable_const) (continuous_abs.measurable.comp hm)

theorem loss_integrable (hm : Measurable f) (hi : Integrable f μ) (L : ℕ) :
    Integrable (loss f L) μ := by
  refine hi.abs.mono' (measurable_loss hm L).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (loss_bound _ _ _).1]
  exact (loss_bound f L x).2

theorem loss_tendsto (hm : Measurable f) (hi : Integrable f μ) :
    Tendsto (fun L => ∫ x, loss f L x ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (F := loss f)
    (f := fun _ => 0) (fun x => |f x|)
    (fun L => (measurable_loss hm L).aestronglyMeasurable) hi.abs
    (fun L => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (loss_bound _ _ _).1]
      exact (loss_bound f L x).2)
    (Eventually.of_forall fun x => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |f x|)]
        with L hL
      simp [loss, hL])
  simpa only [integral_zero] using h

end Truncation

end Directions.BandGap.Lift.Rank.Wild
