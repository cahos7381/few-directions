/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.RowProduct

/-!
# Continuous tests above and below an interval with moving endpoints
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Passage

open MeasureTheory Topology Function
open _root_.Lift30.Row


def tent (t d : ℝ) := min (t-min 0 d) (max 0 d-t)

theorem tent_pos (t d : ℝ) : 0 < tent t d ↔ t ∈ Set.Ioo (min 0 d) (max 0 d) := by
  simp [tent]

theorem tent_nonneg (t d : ℝ) : 0 ≤ tent t d ↔ t ∈ Set.Icc (min 0 d) (max 0 d) := by
  simp [tent]

def ramp (n : ℕ) (s : ℝ) := min 1 (max 0 (n*s))

theorem ramp_bounds (n : ℕ) (s : ℝ) : 0 ≤ ramp n s ∧ ramp n s ≤ 1 :=
  ⟨le_min one_pos.le (le_max_left ..),min_le_left ..⟩

theorem ramp_zero (n : ℕ) {s : ℝ} (hs : s ≤ 0) : ramp n s = 0 := by
  rw [ramp,max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs),min_eq_right one_pos.le]

theorem ramp_full {s : ℝ} (hs : 0 < s) : ∀ᶠ n in atTop, ramp n s = 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/s))]
    with n hn
  exact min_eq_left (((div_le_iff₀ hs).mp hn).trans (le_max_right ..))

variable {K : Type*} [MetricSpace K]

def low (v g : C(K,ℝ)) (a : ℝ) (n : ℕ) : C(ℝ × K,ℝ) :=
  ⟨fun p => ramp n (tent p.1 (v p.2-a)) * g p.2,by unfold ramp tent;fun_prop⟩

def high (v g : C(K,ℝ)) (a : ℝ) (n : ℕ) : C(ℝ × K,ℝ) :=
  ⟨fun p => (1-ramp n (-tent p.1 (v p.2-a))) * g p.2,by unfold ramp tent;fun_prop⟩

variable {v g : C(K,ℝ)} {a t : ℝ} {y : K}

theorem low_le (hg : 0 ≤ g y) {P : Prop} [Decidable P]
    (hp : 0 < tent t (v y-a) → P) (n : ℕ) :
    low v g a n (t,y) ≤ if P then g y else 0 := by
  change ramp n _ * _ ≤ _
  split
  · exact mul_le_of_le_one_left hg (ramp_bounds n _).2
  next h => rw [ramp_zero n (le_of_not_gt (mt hp h)),zero_mul]

theorem le_high (hg : 0 ≤ g y) {P : Prop} [Decidable P]
    (hp : P → 0 ≤ tent t (v y-a)) (n : ℕ) :
    (if P then g y else 0) ≤ high v g a n (t,y) := by
  change _ ≤ (1-ramp n _) * _
  split
  next h => rw [ramp_zero n (neg_nonpos.mpr (hp h)),sub_zero,one_mul]
  exact mul_nonneg (sub_nonneg.mpr (ramp_bounds n _).2) hg

theorem low_end (v g : C(K,ℝ)) (a t : ℝ) (y : K) :
    ∀ᶠ n in atTop, low v g a n (t,y) =
      (Set.Ioo (min 0 (v y-a)) (max 0 (v y-a))).indicator (fun _ => g y) t := by
  simp only [low,ContinuousMap.coe_mk]
  by_cases he : 0 < tent t (v y-a)
  · filter_upwards [ramp_full he] with n hn
    rw [hn,one_mul,Set.indicator_of_mem ((tent_pos ..).mp he)]
  filter_upwards with n
  rw [ramp_zero n (le_of_not_gt he),zero_mul,Set.indicator_of_notMem (mt (tent_pos ..).mpr he)]

theorem high_end (v g : C(K,ℝ)) (a t : ℝ) (y : K) :
    ∀ᶠ n in atTop, high v g a n (t,y) =
      (Set.Icc (min 0 (v y-a)) (max 0 (v y-a))).indicator (fun _ => g y) t := by
  by_cases he : 0 ≤ tent t (v y-a)
  · filter_upwards with n
    simp only [high,ContinuousMap.coe_mk,ramp_zero n (neg_nonpos.mpr he),sub_zero,one_mul,
      Set.indicator_of_mem ((tent_nonneg ..).mp he)]
  filter_upwards [ramp_full (neg_pos.mpr (lt_of_not_ge he))] with n hn
  simp only [high,ContinuousMap.coe_mk,hn,sub_self,zero_mul,
    Set.indicator_of_notMem (mt (tent_nonneg ..).mpr he)]

end Directions.BandGap.Lift.Passage
