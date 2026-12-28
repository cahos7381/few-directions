module

public import Directions.Occupancy.LookThreshold
public import Directions.Occupancy.TenthFraction

/-!
# Converting the ten-power hypothesis to the hull classification threshold
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {C n v : ℕ}

theorem threshold_tenth (hc : 0 < C) (hn : 5*10^93*C^10 ≤ n^3) (hv : n ≤ C*v+1) :
    Views.budget 3 ≤ n ∧ 2*10^93*n^7 ≤ v^10 := by
  have hl : Views.budget 3 ≤ n := by
    by_contra! h
    have hm := (Nat.mul_le_mul_left (5*10^93) (Nat.one_le_pow 10 C hc)).trans
      (hn.trans (Nat.pow_le_pow_left h.le 3))
    norm_num [Views.budget] at hm
  have hm : 99*n ≤ 100*(C*v) := by
    have hh : 100 ≤ Views.budget 3 := by decide
    omega
  refine ⟨hl,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 100^10*C^10)
  linarith only [Nat.mul_le_mul_right (n^7) hn,Nat.pow_le_pow_left hm 10,Nat.zero_le (n^10)]

theorem convex_tenth (hv : v ≤ n) (hn : 0 < n) (hh : 10^94*n^7 ≤ v^10) :
    ∃ C : ℕ, 0 < C ∧ sevenThreshold C ≤ n ∧ n ≤ C*v := by
  have hd : 0 < v := by
    by_contra! he
    rw [show v = 0 by omega,zero_pow (by decide : 10 ≠ 0)] at hh
    exact (by positivity : 0 < 10^94*n^7).not_ge hh
  let C := n/v+1
  have hc : 2 ≤ C := Nat.succ_le_succ (Nat.div_pos hv hd)
  refine ⟨C,by omega,?_,((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)).le⟩
  have hl : 10^94*(C-1)^10 ≤ n^3 := by
    have hC : (C-1)*v ≤ n := by simp [C,Nat.div_mul_le_self]
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hd 10)
    linarith only [Nat.pow_le_pow_left hC 10,Nat.mul_le_mul_left (n^3) hh]
  rw [sevenThreshold]
  split
  next h =>
    apply Views.Tenth.monotone_pow (by decide : 3 ≠ 0)
    have hx := Nat.mul_le_mul_left 60000000000000 (Nat.pow_le_pow_left (by omega : C ≤ 64) 4)
    unfold Views.budget
    exact (Nat.pow_le_pow_left hx 3).trans ((by decide :
      (60000000000000*64^4)^3 ≤ 10^94*1).trans
        ((Nat.mul_le_mul_left _ (Nat.one_le_pow 10 (C-1) (by omega))).trans hl))
  next h =>
    apply (min_le_right ..).trans ((min_le_right ..).trans (combinedThreshold_le.mpr (Or.inl ?_)))
    have h₁ := Nat.pow_le_pow_left (show 63*C ≤ 64*(C-1) by omega) 10
    linarith only [h₁,hl,Nat.zero_le ((C-1)^10)]

end Directions
