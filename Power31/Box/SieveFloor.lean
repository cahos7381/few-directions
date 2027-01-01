/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Box.SieveTail

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Box

/-! The lower-order gain when the side length minus one has many small divisors. -/

variable {d n m L : ℕ}

def divisorMass (d m n : ℕ) : ℝ :=
  ∑ j ∈ range n, ((↑(m/(j+1) : ℕ):ℝ)+1)^d

def firstGain (d m : ℕ) : ℝ := ((m:ℝ)+1)^d - (m:ℝ)^d

theorem pow_margin (hd : 2 ≤ d) {a : ℝ} (ha : 1 ≤ a) :
    a^d + a ≤ (a+1)^d := by
  have hn : 0 ≤ a := zero_le_one.trans ha
  have h := le_self_pow₀ ha (show d-1 ≠ 0 by omega)
  calc
    _ ≤ a^d + a^(d-1) := add_le_add_right h _
    _ = a^(d-1)*(a+1) := by rw [mul_add,mul_one,←pow_succ,Nat.sub_add_cancel (by omega)]
    _ ≤ (a+1)^(d-1)*(a+1) := by gcongr;linarith
    _ = _ := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]

theorem divisor_estimate (hd : 2 ≤ d) (hm : 0 < m) (hl : 0 < L)
    (hdiv : ∀ j < L, j+1 ∣ m) (j : ℕ) :
    (m:ℝ)^d * boxWeight d j + (if j < L then (m:ℝ)*(1/((j:ℝ)+1)) else 0) +
      (if j=0 then firstGain d m - (m:ℝ) else 0) ≤ ((↑(m/(j+1) : ℕ):ℝ)+1)^d := by
  by_cases hj : j=0
  · subst j
    simp [hl,boxWeight,firstGain]
  rw [ite_eq_right hj,add_zero,boxWeight,←div_eq_mul_one_div,←div_pow]
  split
  · rename_i hh
    have hv := hdiv j hh
    have h₁ : 1 ≤ (m:ℝ)/((j:ℝ)+1) := by
      rw [le_div_iff₀ (by positivity),one_mul]
      exact_mod_cast Nat.le_of_dvd hm hv
    rw [Nat.cast_div_charZero hv,Nat.cast_succ,←div_eq_mul_one_div]
    exact pow_margin hd h₁
  rw [add_zero]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ m (Nat.succ_pos j)).le

theorem divisor_total (hd : 2 ≤ d) (hm : 0 < m) (hl : 0 < L) (hn : L ≤ n)
    (hdiv : ∀ j < L, j+1 ∣ m) :
    (m:ℝ)^d * (∑ j ∈ range n, boxWeight d j) +
      (m:ℝ)*(∑ j ∈ range L, 1/((j:ℝ)+1)) + (firstGain d m - m) ≤ divisorMass d m n := by
  have hh := sum_le_sum (s:=range n) (fun j _ => divisor_estimate hd hm hl hdiv j)
  have hs : (range n).filter (fun j => j < L) = range L := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←sum_filter,hs,←mul_sum,
    sum_ite_eq',ite_eq_left (mem_range.mpr (hl.trans_le hn))] at hh
  exact hh

end Directions.BandGap.Lift.Box
