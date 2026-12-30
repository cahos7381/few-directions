/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FixedPrior
/-!
# A regular witness with saving at least seven throughout the preperiod
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {k : ℕ}

theorem ceil_multiple (hn : 0<n) (ht : 0<t) :
    ∃ k : ℕ, 0<k ∧ n≤k*t ∧ k*t<n+t := by
  let k := (n-1)/t+1
  refine ⟨k,Nat.succ_pos _,?_,?_⟩
  · have h := Nat.lt_mul_div_succ (n-1) ht
    unfold k
    rw [mul_comm]
    omega
  have h := Nat.div_mul_le_self (n-1) t
  unfold k
  rw [add_mul,one_mul]
  omega

theorem small_index (hd : 12≤d) (hB : n≤2*d^2+2)
    (hh : k*(4*d)<n+4*d) : 2*k≤d+2 := by
  by_contra! h
  have h' := Nat.mul_le_mul_right d h
  nlinarith

theorem cap_round (hn : 1000≤n) (hd : 0<d) (hb : n≤cap d+2) :
    ∃ k t : ℕ, 0<k ∧ Eligible d t ∧ n≤k*t ∧ (2*k-1)*t+7≤2*n := by
  have hd' : 12≤d := by
    have he : 2≤d := by
      by_contra! hx
      rw [show d=1 by omega,cap_one] at hb
      omega
    have hh := cap_upper_four he
    by_contra! hl
    nlinarith
  have hB := cap_upper (by omega : 3≤d)
  obtain ⟨k,hk,hk₁,hk₂⟩ := ceil_multiple (by omega : 0<n) (by omega : 0<4*d)
  obtain ⟨u,hu,hu₁,hu₂⟩ := ceil_multiple (by omega : 0<n) (by omega : 0<2*k)
  let t := 2*u
  have h₁ : n≤k*t := by rw [show k*t=u*(2*k) by unfold t;ring];exact hu₁
  have h₂ : k*t<n+2*k := by rw [show k*t=u*(2*k) by unfold t;ring];exact hu₂
  have ht : t≤4*d := by
    by_contra! hx
    have he : 4*d+2≤t := by unfold t at *;omega
    have := Nat.mul_le_mul_left k he
    rw [mul_add,mul_comm k 2] at this
    omega
  have hl : 4*k+7≤t := by
    by_cases h : k≤3
    · have := Nat.mul_le_mul_right t h
      omega
    have h₃ := small_index hd' (by omega : n≤2*d^2+2) hk₂
    have ht' : 3*d≤t := by
      apply Nat.le_of_mul_le_mul_left _ hk
      have hr := Nat.mul_le_mul_right d (show 4≤k by omega)
      nlinarith
    omega
  refine ⟨k,t,hk,even_eligible (even_iff_two_dvd.mpr (dvd_mul_right ..)) (by omega) ht,h₁,?_⟩
  rw [Nat.sub_mul,one_mul,mul_assoc]
  have := Nat.le_mul_of_pos_left t hk
  omega

theorem preperiod_seven (hn : 1000≤n) (hd : 0<d) (hb : n≤cap d+2) :
    7≤budgetSaving d n := by
  obtain ⟨k,t,hk,ha,hl,hu⟩ := cap_round hn hd hb
  have ht := ha.1
  have h : Affordable d n (2*n-(2*k-1)*t) :=
    ⟨t,ha,.inr (.inr (.inl ⟨by omega,
      (offset_iff (by omega) (by omega)).mpr ⟨k,hk,hl,by omega⟩⟩))⟩
  exact le_trans (by omega) h.le_saving

theorem saving_bound {M : ℕ} (hn : 0<n) (hs : M+7≤2*n)
    (ha : Allowed n M t) (hφ : t.totient≤2*d) :
    2*n≤M+budgetSaving d n := by
  have hb := ha.bounds
  obtain ⟨k,hk,hl,hu⟩ := ha
  have h : Affordable d n (2*n-(2*k-1)*t) :=
    ⟨t,⟨by omega,hφ⟩,.inr (.inr (.inl ⟨by omega,
      (offset_iff hn (by omega)).mpr ⟨k,hk,hl,by omega⟩⟩))⟩
  have := h.le_saving
  omega

end Directions.BandGap.Lift.Drop
