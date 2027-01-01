/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.RealTower.TowerCut

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Choosing the height of the tower and charging the last increment. -/

namespace Boundary

namespace Tower

namespace Uniform

variable {n r k m t : ℕ}

def threshold (n r : ℕ) := r*n^3*2^n

theorem choose_height (hr : 3 ≤ r) (hk : threshold 3 r ≤ k) :
    ∃ n ≥ 3, threshold n r ≤ k ∧ k < threshold (n+1) r := by
  have hex : ∃ m, 3 ≤ m ∧ k < threshold m r := by
    let m := k+3
    have hp : 0 < r*m^3 := by unfold m; positivity
    refine ⟨m,by unfold m;omega,?_⟩
    calc
      k < m := by unfold m;omega
      _ < 2^m := Nat.lt_two_pow_self
      _ ≤ threshold m r := Nat.le_mul_of_pos_left _ hp
  let m := Nat.find hex
  obtain ⟨hm,hn⟩ := Nat.find_spec hex
  change 3≤m at hm
  change k < threshold m r at hn
  have hne : m≠3 := fun h => by rw [h] at hn;omega
  have hu : ¬ (3 ≤ m-1 ∧ k < threshold (m-1) r) := Nat.find_min hex (by change m-1<m;omega)
  exact ⟨m-1,by omega,by omega,by rwa [Nat.sub_add_cancel (show 1≤m by omega)]⟩

theorem step_three (hn : 3 ≤ n) : (n+1)^3 ≤ 2^(2*n) := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.mul_succ,pow_add]
    calc
      (n+1+1)^3 ≤ (n+1)^3 * 2^2 := by
        have h : 0 ≤ n^3 := Nat.zero_le _
        nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem log_two : Real.log 2 ≤ 5/7 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ (22/21:ℝ)^15 by norm_num)
  rw [Real.log_pow] at h
  have hu := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<22/21)
  norm_num at h
  linarith

theorem log_from_power (hr : 3 ≤ r) (h : r+k ≤ r*2^n) :
    1+Real.log (1+(k:ℝ)/r) ≤ 1 + n*(5/7:ℝ) := by
  have hp : (0:ℝ) < r := by exact_mod_cast (by omega : 0<r)
  have he : 1+(k:ℝ)/r ≤ 2^n := by
    rw [add_div_eq_mul_add_div _ _ hp.ne',div_le_iff₀ hp]
    have hu : (r:ℝ)+k ≤ r*2^n := by exact_mod_cast h
    linarith
  have hu := Real.log_le_log (by positivity) he
  rw [Real.log_pow] at hu
  have hv := mul_le_mul_of_nonneg_left log_two (Nat.cast_nonneg (α:=ℝ) n)
  linarith

theorem log_scale (hn : 3 ≤ n) (hr : 3 ≤ r) (hu : k < threshold (n+1) r) :
    1+Real.log (1+(k:ℝ)/r) ≤ 3*(n:ℝ) := by
  have hh : threshold (n+1) r ≤ r*2^(3*n+1) := by
    calc
      _ ≤ r * 2^(2*n) * 2^(n+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (step_three hn))
      _ = _ := by rw [mul_assoc,←pow_add,show 2*n+(n+1)=3*n+1 by omega]
  have hs : r+k ≤ r*2^(3*n+2) := by
    have ht : r ≤ r*2^(3*n+1) := Nat.le_mul_of_pos_right _ (by positivity)
    rw [show 3*n+2=3*n+1+1 by omega,pow_succ,←mul_assoc]
    omega
  have hv := log_from_power hr hs
  push_cast at hv
  have hw : (3:ℝ)≤n := by exact_mod_cast hn
  linarith

theorem charge (hn : 3 ≤ n) (hr : 3 ≤ r) (hk : threshold n r ≤ k)
    (ht : t ≤ k + n^2*2^n) (hm : m ≤ t + 2*(t/n) + 1) :
    (m-k-1) * (3*n) ≤ 8*k := by
  let d := n^2*2^n
  have hl : 3 * (d*n) ≤ k := by
    apply le_trans _ hk
    calc
      _ = 3*n^3*2^n := by unfold d;ring
      _ ≤ threshold n r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)
  have hd : 2*d ≤ d*n := by rw [mul_comm 2];exact Nat.mul_le_mul_left _ (by omega)
  have hv := Nat.mul_le_mul_right n (show t ≤ k + d from ht)
  have hw := Nat.mul_le_mul_right n hm
  rw [add_mul] at hv
  rw [add_mul,add_mul,one_mul,mul_assoc 2] at hw
  have hu := Nat.div_mul_le_self t n
  rw [←mul_assoc,mul_comm _ 3,mul_assoc,Nat.sub_mul,Nat.sub_mul,one_mul]
  change t ≤ k + d at ht
  omega

end Uniform

end Tower

end Boundary

end Directions.Critical
