module

public import Lift30.Local.LocalLagCounts

/-! # The root distance cocycle has positive Cesàro return probability -/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift
open Directions.LatticeGap Rank

namespace LocalTriangle

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {F : Flow Ω} {A : Ω → ℤ → ℝ} {d n : ℕ}

def abundant (F : Flow Ω) (A : Ω → ℤ → ℝ) (d M : ℕ) :=
  {ω | ∀ n : ℕ, M ≤ n → n^3 ≤ 3 * count F A d n ω}

namespace Follower

variable (h : Follower F μ A)
include h

omit [IsFiniteMeasure μ] in
theorem abundant_measurable (d M : ℕ) : MeasurableSet (abundant F A d M) := by
  simp only [abundant,Set.ofPred_forall]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
  have hm := measurableSet_le (measurable_const (a:=(n:ℝ)^3))
    ((measurable_const (a:=(3:ℝ))).mul (h.measurable_count d n))
  convert hm using 1
  ext ω
  simp only [Set.mem_ofPred_eq,Pi.mul_apply]
  norm_cast

theorem abundant_bound {M : ℕ} (hd : 0 < d) (hn : 0 < n) (hM : M ≤ n) :
    μ.real (abundant F A d M) ≤
      (9*(2*(d:ℝ)+1)*(2*d))*axisMean 1 (2*d*n) (mass μ A) := by
  let S := abundant F A d M
  have h₀ : μ.real S * (n:ℝ)^3 ≤ 3 * ∫ ω, (count F A d n ω:ℝ) ∂μ := by
    have hm := h.abundant_measurable d M
    rw [← smul_eq_mul,← integral_indicator_const _ hm,← integral_const_mul]
    refine integral_mono ((integrable_const _).indicator hm)
      ((h.integrable_count d n).const_mul _) fun ω => ?_
    by_cases hs : ω ∈ S
    · rw [Set.indicator_of_mem hs]
      exact_mod_cast hs n hM
    rw [Set.indicator_of_notMem hs]
    exact mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (Nat.cast_nonneg _)
  have hc : ((ranks n).card:ℝ) * (Tail.axis (d*n)).card ≤
      3*(n:ℝ) * ((2*(d:ℝ)+1)*n) := by
    rw [ranks_card,Tail.size_axis]
    push_cast
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hs : 0 ≤ ∑ j ∈ intWindow 1 (2*d*n), mass μ A j :=
    sum_nonneg fun _ _ => measureReal_nonneg
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^3 by positivity)
  refine (h₀.trans (mul_le_mul_of_nonneg_left ((h.integral_bound d n).trans
    (mul_le_mul_of_nonneg_right hc hs)) (by norm_num))).trans_eq ?_
  unfold axisMean
  push_cast
  field_simp
  ring

theorem null_abundant (hz : Tendsto (fun n => axisMean 1 n (mass μ A)) atTop (𝓝 0))
    (hd : 0 < d) (M : ℕ) : μ (abundant F A d M) = 0 := by
  have he : Tendsto (fun n => 2*d*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (show 0 < 2*d by positivity)) tendsto_id
  have ht := (hz.comp he).const_mul (9*(2*(d:ℝ)+1)*(2*d))
  rw [mul_zero] at ht
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  refine le_antisymm (ge_of_tendsto ht ?_) measureReal_nonneg
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop M] with n hn hM
  exact h.abundant_bound hd hn hM

theorem recurrence [NeZero μ] (hp : ∀ᵐ ω ∂μ, ∃ d : ℕ, 0 < d ∧ ∀ᶠ n in atTop,
    n^3 ≤ 3 * count F A d n ω) :
    ¬ Tendsto (fun n => axisMean 1 n (mass μ A)) atTop (𝓝 0) := by
  intro hz
  have he : ∀ᵐ ω ∂μ, ∀ d : ℕ, 0 < d → ∀ M, ω ∉ abundant F A d M := by
    refine ae_all_iff.mpr fun d => ae_all_iff.mpr fun hd => ae_all_iff.mpr fun M => ?_
    simpa only [ae_iff,Set.ofPred_mem_eq,not_not] using h.null_abundant hz hd M
  obtain ⟨ω,⟨d,hd,hh⟩,hw⟩ := (hp.and he).exists
  obtain ⟨M,hM⟩ := eventually_atTop.mp hh
  exact hw d hd M hM

end Follower
end LocalTriangle

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedField E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {μ : Measure Ω} [IsFiniteMeasure μ] [NeZero μ]
  {F : Flow Ω} {P : Ω → Profile} {V : Ω → ℤ → E}

theorem LocalRowLaw.recurrence (h : LocalRowLaw F μ P) (hV : LocalHorizontal F μ V) :
    ¬ Tendsto (fun n => axisMean 1 n (fun j =>
      μ.real {ω | |mateLog F V ω j - mateLog F V ω 0| ≤ Real.log 2})) atTop (𝓝 0) :=
  LocalTriangle.Follower.recurrence
    ⟨h.stationary,hV.measurable_mateLog h.stationary,hV.mateLog_add⟩ (h.log_pairs hV)

end Directions.BandGap.Lift
