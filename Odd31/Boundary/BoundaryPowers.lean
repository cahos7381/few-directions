/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Boundary.BoundaryRadix

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

/-! An arbitrary power estimate for a large common affine image.
We use 2p+2 digits to obtain the exponent p/(p+1). -/

open Words

variable {A D : Finset ℝ} {S : Finset ℂ} {r p m : ℕ}

def factor (p : ℕ) := 64*2^(2*p+2)

theorem digit_inequality (h : Obstruction A S D)
    (hd : D.card ≤ A.card+r) (hr : S.card ≤ 3*r) (hm : 2≤m)
    (hk : 10*2^(2*p+2)*r*m^2 < A.card) : (m^2)^p*S.card ≤ factor p*r := by
  let d := 2*p+2
  obtain ⟨B,hB,hb⟩ := triple_seed h.cover hd h.regular h.noncol
  obtain ⟨z,hz,h₁,h₂⟩ := h.scale
  have hh := ratio_near h.cover hd h.regular h.unit hz
  rw [show ratio 1 z = act z by funext w; simp [ratio]] at hh
  obtain ⟨q,hq,hc,hi⟩ := both_scales (h.regular _ hz) h₁ h₂ hh
  obtain ⟨t,ht,hv,hd'⟩ := contract hm hq hc hi
  have h₃ : bill r m d ≤ 2^d*(5*m^2*r) :=
    Nat.mul_le_mul_right _ (Nat.sub_le ..)
  have hu := digit_upper (d:=d) hm ht hv hd' hB
    (lt_of_le_of_lt ((Nat.mul_le_mul_left _ h₃).trans
      (by unfold d;ring_nf;exact le_rfl)) hk)
  have h₄ : S.card*(m^d-1) ≤ 3*(4*bill r m d+1) := calc
    _ ≤ 3*(B.card-1)*(m^d-1) := Nat.mul_le_mul_right _ hb
    _ = 3*((B.card-1)*(m^d-1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 3 hu
  have hp : 1≤m^d := Nat.one_le_pow _ _ (by omega)
  have h₅ : S.card*m^d ≤ 12*(2^d*(5*m^2*r))+3+S.card := by
    rw [Nat.mul_sub,Nat.mul_one] at h₄
    omega
  have hs := three_points h.noncol
  have h₆ : 4*r ≤ 2^d*m^2*r :=
    Nat.mul_le_mul_right _ ((show 4 ≤ m^2 by nlinarith).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos d)))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m^2 by positivity)
  calc
    _ = S.card*m^d := by unfold d;rw [pow_add,pow_mul]; ring
    _ ≤ _ := h₅
    _ ≤ factor p*r*m^2 := by
      change _ ≤ 64*2^d*r*m^2
      nlinarith

theorem threshold_pair {k t : ℕ} (ht : 0<t) (hk : t*4<k) :
    ∃ m : ℕ, 2≤m ∧ t*m^2<k ∧ k≤4*t*m^2 := by
  have hex : ∃ i : ℕ, k ≤ t*i^2 :=
    ⟨k,(show k ≤ k^2 by nlinarith).trans (Nat.le_mul_of_pos_left _ ht)⟩
  let j := Nat.find hex
  have hu : k ≤ t*j^2 := Nat.find_spec hex
  have hj : 2<j := by
    by_contra! hh
    have he := Nat.mul_le_mul_left t (show j^2≤4 by nlinarith)
    omega
  refine ⟨j-1,by omega,lt_of_not_ge (Nat.find_min hex (show j-1<j by omega)),hu.trans ?_⟩
  rw [mul_comm 4 t,mul_assoc]
  apply Nat.mul_le_mul_left
  have h₁ : j ≤ 2*(j-1) := by omega
  exact (Nat.pow_le_pow_left h₁ 2).trans (by ring_nf;exact le_rfl)

theorem common_power (h : Obstruction A S D) (hd : D.card ≤ A.card+r)
    (hr : S.card ≤ 3*r) (p : ℕ) :
    A.card^p*S.card ≤ (factor p*r)^(p+1) := by
  have hs := three_points h.noncol
  have hf : 3 ≤ factor p := by
    unfold factor
    have := Nat.two_pow_pos (2*p+2)
    omega
  have hh : S.card ≤ factor p*r := hr.trans (Nat.mul_le_mul_right _ hf)
  by_cases hl : A.card ≤ factor p*r
  · rw [pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hl p) hh
  let t := 10*2^(2*p+2)*r
  have hu : 4*t ≤ factor p*r := by unfold t factor;ring_nf; omega
  have ht : 0<t := by
    have hr' : 0<r := by omega
    unfold t
    positivity
  obtain ⟨m,hm,hk,he⟩ := threshold_pair ht
    (by rw [mul_comm];exact hu.trans_lt (lt_of_not_ge hl))
  have hn := digit_inequality (p:=p) h hd hr hm hk
  calc
    _ ≤ (factor p*r*m^2)^p*S.card :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (he.trans (Nat.mul_le_mul_right _ hu)) p)
    _ = (factor p*r)^p*((m^2)^p*S.card) := by rw [mul_pow,mul_assoc]
    _ ≤ (factor p*r)^p*(factor p*r) := Nat.mul_le_mul_left _ hn
    _ = _ := (pow_succ _ _).symm

end Boundary

end Directions.Critical
