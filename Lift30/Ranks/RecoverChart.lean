module

public import Lift30.Ranks.RecoverRatio

/-! # Reading the horizontal chart from the measured crossing times

An auxiliary particle beyond every fixed label avoids the exceptional
fibers of the calibrated clock. Each valid choice gives the same coordinate. -/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank.Recover

def readRatio (H : ℤ → ℤ → ℝ) (i k : ℤ) : ℝ :=
  (H k 0-H i k)/(H i 0-H i k)

def raw (H : ℤ → ℤ → ℝ) (i : ℤ) : ℝ :=
  if i = 0 then 0 else limsup (fun k : ℕ => readRatio H i k / readRatio H 1 k) atTop

def readX (H : ℤ → ℤ → ℝ) (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  if v 0 < v 1 then -(raw H i) else raw H i

def frameX (X : Clock) (n : ℕ) (i : ℤ) : ℝ := (X n i-X n 0)/|X n 1-X n 0|

def x (d : Diagram) (v : ℤ → ℝ) (θ : Ratios) := readX (time d θ) v

variable {d : Diagram} {v : ℤ → ℝ} {t X U : Clock} {θ : Ratios}

namespace Sight

variable (h : Sight d v θ t X U)
include h

theorem usable (i : ℤ) : ∀ᶠ k : ℕ in atTop,
    i ≠ (k:ℤ) ∧ (k:ℤ) ≠ 0 ∧ time d θ i 0 ≠ time d θ k 0 := by
  obtain ⟨M,hM⟩ := (h.finite 0 (d.hit i 0)).bddAbove
  filter_upwards [eventually_gt_atTop (M.natAbs+i.natAbs)] with k hk
  refine ⟨by omega,by omega,?_⟩
  intro he
  have hu := hM (show (k:ℤ) ∈ {l | time d θ l 0 = dial θ (d.hit i 0)} from he.symm)
  omega

theorem raw_limit (i : ℤ) : Tendsto (rel X i 1 0) atTop (𝓝 (raw (time d θ) i)) := by
  by_cases hi : i = 0
  · subst i
    unfold rel
    simp [raw]
  let f := fun k : ℕ => readRatio (time d θ) i k / readRatio (time d θ) 1 k
  have ht : ∀ᶠ k : ℕ in atTop, Tendsto (rel X i 1 0) atTop (𝓝 (f k)) := by
    filter_upwards [h.usable i,h.usable 1] with k hk h₁
    have ht₀ := h.relative hk.1 hk.2.1 hi hk.2.2
    have ht₁ := h.relative h₁.1 h₁.2.1 one_ne_zero h₁.2.2
    have hn : readRatio (time d θ) 1 k ≠ 0 := by
      intro he
      apply h.no_collapse one_ne_zero h₁.2.1
      rw [← he]
      exact ht₁
    apply (ht₀.div ht₁ hn).congr'
    filter_upwards [h.apart hk.2.1] with n hh
    exact div_div_div_cancel_right₀ hh _ _
  obtain ⟨k,hk⟩ := ht.exists
  have hf : Tendsto f atTop (𝓝 (f k)) :=
    tendsto_const_nhds.congr' (ht.mono fun _ hh => tendsto_nhds_unique hk hh)
  rw [raw,ite_eq_right hi]
  exact hf.limsup_eq.symm ▸ hk

theorem limit (i : ℤ) :
    Tendsto (fun n => frameX X n i) atTop (𝓝 (x d v θ i)) := by
  rw [x,readX]
  split
  next he =>
    apply (h.raw_limit i).neg.congr'
    filter_upwards [order h.drifts h.marks he] with n hn
    simp only [frameX,rel,abs_of_neg (sub_neg.mpr hn),div_neg]
  next he =>
    have hv := lt_of_le_of_ne (le_of_not_gt he) (h.distinct.ne one_ne_zero)
    apply (h.raw_limit i).congr'
    filter_upwards [order h.drifts h.marks hv] with n hn
    simp only [frameX,rel,abs_of_pos (sub_pos.mpr hn)]

theorem base : x d v θ 0 = 0 ∧ x d v θ 1 ≠ 0 := by
  constructor
  · simp [x,readX,raw]
  have hr : raw (time d θ) 1 = 1 := by
    apply tendsto_nhds_unique (h.raw_limit 1)
    apply tendsto_const_nhds.congr'
    filter_upwards [h.apart (show (1:ℤ) ≠ 0 by decide)] with n hn
    exact (div_self hn).symm
  rw [x,readX,hr]
  split <;> simp

theorem injective : Injective (x d v θ) := by
  intro i j he
  by_contra hn
  obtain ⟨k,hk⟩ : ∃ k, x d v θ k ≠ x d v θ j := by
    by_cases h₀ : x d v θ j = 0
    · exact ⟨1,h₀.symm ▸ h.base.2⟩
    exact ⟨0,by rw [h.base.1]; exact Ne.symm h₀⟩
  have ht := ((h.limit i).sub (h.limit j)).div
    ((h.limit k).sub (h.limit j)) (sub_ne_zero.mpr hk)
  rw [he,sub_self,zero_div] at ht
  apply h.no_collapse hn (ne_of_apply_ne _ hk)
  apply ht.congr'
  filter_upwards [h.apart (show (1:ℤ) ≠ 0 by decide)] with n hu
  simp only [frameX,rel,← sub_div,sub_sub_sub_cancel_right]
  exact div_div_div_cancel_right₀ (abs_ne_zero.mpr hu) _ _

theorem positive : ∀ᶠ n in atTop, 0 < |X n 1-X n 0| :=
  (h.apart (show (1:ℤ) ≠ 0 by decide)).mono fun _ hn => abs_pos.mpr hn

theorem opposite : Opposite (x d v θ) v := by
  intro i j hv
  apply lt_of_le_of_ne _ (h.injective.ne (ne_of_apply_ne v hv.ne'))
  apply le_of_tendsto_of_tendsto (h.limit i) (h.limit j)
  filter_upwards [order h.drifts h.marks hv,h.positive] with n hn hp
  exact div_le_div_of_nonneg_right (sub_le_sub_right hn.le _) hp.le

end Sight

end Directions.BandGap.Lift.Rank.Recover
