module

public import Directions.Classification.Escape28Potential

/-!
# Vanishing deletions preserve the empirical measure and the weak direction cap
-/

@[expose] public section
noncomputable section

open Finset Complex MeasureTheory Filter
open scoped Classical Topology

namespace Directions.BandGap.Escape28
open OpenAngle28

variable {S G : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {B c : ℝ}

structure Trim (S G : ℕ → Finset ℂ) : Prop where
  sub : ∀ i, G i ⊆ S i
  thin : ∀ k : ℕ, 0 < k → ∀ᶠ i in atTop, k*(S i \ G i).card ≤ (S i).card

theorem Trim.half (h : Trim S G) : ∀ᶠ i in atTop, (S i).card ≤ 2*(G i).card := by
  filter_upwards [h.thin 2 (by decide)] with i hi
  have hh := card_sdiff_add_card_eq_card (h.sub i)
  omega

theorem Trim.size (h : Trim S G) (hs : Tendsto (fun i => (S i).card) atTop atTop) :
    Tendsto (fun i => (G i).card) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [h.half,hs.eventually (eventually_ge_atTop (2*n))] with i hi hn
  omega

theorem Trim.zero (h : Trim S G) (hs : ∀ i, (S i).Nonempty) :
    Tendsto (fun i => ((S i \ G i).card:ℝ)/(S i).card) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have hp : 0 < (k:ℝ) := lt_trans (by positivity) hk
  filter_upwards [h.thin k (by exact_mod_cast hp)] with i hi
  have hn : (0:ℝ) < (S i).card := by exact_mod_cast card_pos.mpr (hs i)
  have hh : (k:ℝ)*(S i \ G i).card ≤ (S i).card := by exact_mod_cast hi
  rw [dist_zero_right,Real.norm_of_nonneg (by positivity),div_lt_iff₀ hn]
  have hu := (div_lt_iff₀ he).mp hk
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [hh,mul_lt_mul_of_pos_right hu hn]

theorem Trim.fraction (h : Trim S G) (hs : ∀ i, (S i).Nonempty) :
    Tendsto (fun i => ((G i).card:ℝ)/(S i).card) atTop (𝓝 1) := by
  have hh := (h.zero hs).const_sub 1
  rw [sub_zero] at hh
  apply hh.congr'
  refine Eventually.of_forall fun i => ?_
  have hn : (0:ℝ) < (S i).card := by exact_mod_cast card_pos.mpr (hs i)
  have hd : ((S i \ G i).card:ℝ)+(G i).card = (S i).card := by
    exact_mod_cast card_sdiff_add_card_eq_card (h.sub i)
  rw [sub_eq_iff_eq_add,← add_div,add_comm,hd,div_self hn.ne']

theorem Trim.empirical (h : Trim S G) (hs : ∀ i, (S i).Nonempty)
    (hb : ∀ i, ∀ p ∈ S i, ‖p‖ ≤ B) (hl : EmpiricalLimit S μ) : EmpiricalLimit G μ := by
  intro f hf
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) B).exists_bound_of_continuousOn hf.continuousOn
  let A := fun i => S i \ G i
  let E := fun i => (∑ p ∈ A i, f p)/((S i).card:ℂ)
  have hE : Tendsto E atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have he := (h.zero hs).mul_const M
    rw [zero_mul] at he
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ he
    intro i
    have hh : (∑ p ∈ A i, ‖f p‖) ≤ ((A i).card:ℝ)*M := by
      rw [← nsmul_eq_mul]
      apply sum_le_card_nsmul
      intro p hp
      exact hM _ (by rw [Metric.mem_closedBall,dist_zero_right]; exact hb _ _ (mem_sdiff.mp hp).1)
    unfold E
    rw [norm_div,Complex.norm_natCast,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((norm_sum_le _ _).trans hh) (by positivity)
  have ht : Tendsto (fun i => ((G i).card:ℂ)/(S i).card) atTop (𝓝 1) := by
    simpa only [Function.comp_def,ofReal_div,ofReal_natCast,ofReal_one] using
      (continuous_ofReal.tendsto _).comp (h.fraction hs)
  have hh := ((hl f hf).sub hE).div ht one_ne_zero
  rw [sub_zero,div_one] at hh
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  have hn : ((S i).card:ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr (hs i)).ne'
  have hd : (∑ p ∈ A i, f p) + ∑ p ∈ G i, f p = ∑ p ∈ S i, f p := sum_sdiff (h.sub i)
  change (BandGap.empirical (S i) f - E i)/_ = _
  unfold BandGap.empirical E
  rw [← hd,← sub_div,add_sub_cancel_left,div_div_div_cancel_right₀ hn]

theorem Trim.direction (h : Trim S G) (hl : Limit S μ Λ B c) : Upper G c := by
  intro ε he
  have ht := hl.ratio.div (h.fraction hl.nonempty) one_ne_zero
  rw [div_one] at ht
  filter_upwards [ht.eventually_lt_const (by linarith [hl.mass] :
      Λ.real Set.univ < c+ε), h.half] with i hi hh
  have hn : (0:ℝ) < (S i).card := by exact_mod_cast card_pos.mpr (hl.nonempty i)
  have hg : (0:ℝ) < (G i).card := by
    have hp := card_pos.mpr (hl.nonempty i)
    exact_mod_cast (show 0 < (G i).card by omega)
  change directionRatio (S i) / ((G i).card / (S i).card:ℝ) < c + ε at hi
  rw [directionRatio,div_div_div_cancel_right₀ hn.ne',div_lt_iff₀ hg] at hi
  rw [card_lines]
  exact (Nat.cast_le.mpr (card_le_card (codes_mono (h.sub i)))).trans hi.le

end Directions.BandGap.Escape28
