/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Box.SieveFloor

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Box

/-! Simultaneous strict gain over the zeta density, including dimension two. -/

variable {d n m M : ℕ}

theorem tail_cost (hd : 2 ≤ d) (hn : 0 < n) (hm : m = M*n) :
    (m:ℝ)^d * (1/(n:ℝ)^(d-1)) = (m:ℝ)*(M:ℝ)^(d-1) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hx : (m:ℝ) = (M:ℝ)*n := by exact_mod_cast hm
  calc
    _ = (m:ℝ) * ((m:ℝ)/n)^(d-1) := by
      rw [div_pow,←mul_div_assoc,←mul_div_assoc,←pow_succ',Nat.sub_add_cancel (by omega),mul_one]
    _ = _ := by rw [hx,mul_div_cancel_right₀ _ hn']

theorem gain_for_multiples (hd : 2 ≤ d) (hM : 0 < M) :
    ∃ n : ℕ, 0 < n ∧
      ((↑(M*n:ℕ):ℝ)^d * boxZeta d + firstGain d (M*n)) < divisorMass d (M*n) n := by
  obtain ⟨L,hl,hH⟩ := ((eventually_gt_atTop 0).and
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
      (eventually_gt_atTop ((M:ℝ)^(d-1)+1)))).exists
  let n := L.factorial
  let m := M*n
  have hL : L ≤ n := Nat.self_le_factorial _
  have hn := hl.trans_le hL
  have hm : 0 < m := Nat.mul_pos hM hn
  have hdiv (j : ℕ) (hj : j < L) : j+1 ∣ m :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial (Nat.succ_pos j) hj) M
  have ht := mul_le_mul_of_nonneg_left (box_tail hd hn) (pow_nonneg (Nat.cast_nonneg m) d)
  rw [mul_add,tail_cost hd hn (show m=M*n from rfl)] at ht
  refine ⟨n,hn,lt_of_lt_of_le ?_ (divisor_total hd hm hl hL hdiv)⟩
  have hs := mul_lt_mul_of_pos_left hH (show 0 < (m:ℝ) by exact_mod_cast hm)
  change (m:ℝ)^d * boxZeta d + firstGain d m < _
  linarith only [ht,hs]

theorem midpoint_bound (hd : 2 ≤ d) (m : ℕ) :
    boxZeta d * (2*(m:ℝ)+1)^d ≤
      (2:ℝ)^d * ((m:ℝ)^d * boxZeta d + firstGain d m) := by
  have h₁ := add_pow_le (show 0 ≤ (m:ℝ) by positivity)
    (show 0 ≤ (m:ℝ)+1 by positivity) d
  rw [show (m:ℝ)+(m+1)=2*m+1 by ring] at h₁
  have h₂ : 0 ≤ firstGain d m := sub_nonneg.mpr
    (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have h₃ := mul_le_mul_of_nonneg_right (boxZeta_le_two hd) h₂
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (2:ℝ)^(d-1) by positivity)
  have h₅ : (2:ℝ)^d = 2^(d-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  apply le_trans (mul_le_mul_of_nonneg_left h₁ (boxZeta_pos hd).le)
  rw [h₅]
  unfold firstGain at h₄ ⊢
  linarith only [h₄]

theorem gain (hd : 2 ≤ d) (hM : 0 < M) :
    ∃ n : ℕ, 0 < n ∧
      boxZeta d * (2*(↑(M*n:ℕ):ℝ)+1)^d < (2:ℝ)^d * divisorMass d (M*n) n := by
  obtain ⟨n,hn,hh⟩ := gain_for_multiples hd hM
  exact ⟨n,hn,(midpoint_bound hd _).trans_lt (mul_lt_mul_of_pos_left hh (by positivity))⟩

end Directions.BandGap.Lift.Box
