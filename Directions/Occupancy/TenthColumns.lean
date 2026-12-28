module

public import Directions.Occupancy.TenthScale

/-!
# Balancing the columns of the sweep without real powers
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

namespace Tenth

variable {D v n r o d q J H K L U T w : ℕ}

namespace Range

variable (h : Range D n r)
include h

theorem columns : ∃ K, 0 < K ∧ r^4 ≤ n*K^9 ∧ n*K^9 ≤ 512*r^4 := by
  have hp := h.pos
  have hr := h.rpos
  have hex : ∃ k : ℕ, r^4 ≤ n*k^9 :=
    ⟨r,(Nat.pow_le_pow_right hr (by decide : 4 ≤ 9)).trans (Nat.le_mul_of_pos_left _ hp)⟩
  let K := Nat.find hex
  have hk : r^4 ≤ n*K^9 := Nat.find_spec hex
  have hk' : 0 < K := by
    by_contra! hn
    rw [show K = 0 by omega,zero_pow (by decide),mul_zero] at hk
    exact (pow_pos hr 4).not_ge hk
  refine ⟨K,hk',hk,?_⟩
  by_cases h₁ : K = 1
  · rw [h₁,one_pow,mul_one]
    have hh := Nat.le_self_pow (by decide : 2 ≠ 0) n
    have h₂ := Nat.pow_le_pow_right hr (by decide : 3 ≤ 4)
    linarith only [h.coarse,hh,h₂,Nat.zero_le n]
  have h₂ : n*(K-1)^9 < r^4 := lt_of_not_ge (Nat.find_min hex (show K-1 < K by omega))
  have h₃ := Nat.pow_le_pow_left (show K ≤ 2*(K-1) by omega) 9
  linarith only [Nat.mul_le_mul_left n h₃,h₂]

theorem wide (hl : r^4 ≤ n*K^9) : 10^20*D^3*n ≤ K^5 := by
  have hn := h.pos
  have hh := Nat.mul_le_mul_right (10^180*n^14)
    (Nat.pow_le_pow_right h.factor (by decide : 27 ≤ 28))
  apply monotone_pow (by decide : 9 ≠ 0)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hn 5)
  linarith only [hh,Nat.pow_le_pow_left h.lower 2,Nat.pow_le_pow_left hl 5]

theorem side (hl : r^4 ≤ n*K^9) : 10^50*r^25 ≤ (K^5)^18 := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos h.pos 10)
  have h₁ := Nat.pow_le_pow_left hl 10
  have h₂ := Nat.mul_le_mul_right (r^25) (Nat.pow_le_pow_left h.coarse 5)
  linarith only [h₁,h₂]

theorem narrow (hl : r^4 ≤ n*K^9) (hu : H^4 ≤ 10^12*r) : 4*H^4 ≤ K^5 := by
  apply monotone_pow (by decide : 18 ≠ 0)
  have h₁ := Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hu) 18
  have h₂ := Nat.mul_le_mul_right (r^18) (Nat.pow_le_pow_left h.big 7)
  linarith only [h₁,h₂,h.side hl,Nat.zero_le (r^18)]

theorem short (hl : r^4 ≤ n*K^9) (hu : H^4 ≤ 10^12*r) (hc : H^2 ≤ r) :
    432*H*r ≤ K^5 := by
  apply monotone_pow (by decide : 18 ≠ 0)
  have h₁ := Nat.mul_le_mul_right (r^18) (Nat.mul_le_mul (Nat.pow_le_pow_left hu 4) hc)
  have h₂ := Nat.mul_le_mul_right (r^23) (Nat.pow_le_pow_left h.big 2)
  linarith only [h₁,h₂,h.side hl,Nat.zero_le (r^23)]

theorem small (hu : n*K^9 ≤ 512*r^4) : K^9 ≤ 512*r^3 := by
  apply Nat.le_of_mul_le_mul_left _ h.rpos
  linarith only [Nat.mul_le_mul_right (K^9) h.le,hu]

theorem upper (hu : n*K^9 ≤ 512*r^4) : K^5 ≤ r^2 := by
  apply monotone_pow (by decide : 9 ≠ 0)
  have h₁ := Nat.pow_le_pow_left (h.small hu) 5
  have h₂ := Nat.mul_le_mul_right (r^15) (Nat.pow_le_pow_left h.big 3)
  linarith only [h₁,h₂,Nat.zero_le (r^15)]

theorem loss (hu : n*K^9 ≤ 512*r^4) (hl : 10^10*r ≤ H^4) (hq : q^2 ≤ 64*n) :
    K^5*q ≤ 200*H*r^2 := by
  have hk : K ≤ H^2 := by
    apply monotone_pow (by decide : 9 ≠ 0)
    have hx := Nat.pow_le_pow_right (by
      have := h.rpos
      by_contra! he
      rw [show H = 0 by omega] at hl
      simp at hl
      omega : 0 < H) (by decide : 12 ≤ 18)
    linarith only [h.small hu,Nat.pow_le_pow_left hl 3,hx,Nat.zero_le (r^3)]
  apply monotone_pow (by decide : 2 ≠ 0)
  have h₁ := Nat.mul_le_mul_right (K^10) hq
  have h₂ := Nat.mul_le_mul hu hk
  linarith only [h₁,h₂,Nat.zero_le (r^4*H^2)]

end Range

end Tenth

end Views

end Directions
