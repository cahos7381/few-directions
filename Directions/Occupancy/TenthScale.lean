module

public import Directions.Occupancy.TenthEnergy
public import Directions.Occupancy.LookConflict

/-!
# Integer scales for the exponent seven tenths
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

namespace Tenth

variable {D v n r o d q J H K L U T w : ℕ}

structure Range (D n r : ℕ) : Prop where
  pos : 0 < n
  factor : 0 < D
  le : r ≤ n
  lower : 10^90*D^14*n^7 ≤ r^10

theorem monotone_pow {x y k : ℕ} (hp : k ≠ 0) (h : x^k ≤ y^k) : x ≤ y := by
  by_contra! hh
  exact (Nat.pow_lt_pow_left hh hp).not_ge h

theorem large (hD : 0 < D) (hn : 0 < n) (hr : r ≤ n)
    (hl : 10^90*D^14*n^7 ≤ r^10) : 10^30 ≤ r := by
  have h := Nat.one_le_pow 14 D hD
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul_left (10^90) h) (Nat.pow_le_pow_left hr 7)
  have ht : 0 < r := Nat.pos_of_ne_zero (fun he => by
    rw [he,zero_pow (by decide)] at hl
    have : 0 < 10^90*D^14*n^7 := by positivity
    omega)
  apply monotone_pow (by decide : 3 ≠ 0)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos ht 7)
  linarith only [h₁,hl]

theorem length (hD : 0 < D) (hn : 0 < n) (hv : v ≤ n)
    (hl : 2*10^93*D^14*n^7 ≤ v^10) (hs : v ≤ 2*r+4) (hr : r ≤ n) : Range D n r := by
  have h₁ := large hD hn hv (show 10^90*D^14*n^7 ≤ v^10 by
    linarith only [hl,Nat.zero_le (D^14*n^7)])
  have h₂ : (10*v)^10 ≤ (21*r)^10 := Nat.pow_le_pow_left (by omega) _
  refine ⟨hn,hD,hr,?_⟩
  linarith only [hl,h₂,Nat.zero_le (D^14*n^7)]

namespace Range

variable (h : Range D n r)
include h

theorem big : 10^30 ≤ r := large h.factor h.pos h.le h.lower

theorem rpos : 0 < r := le_trans (by decide : 0 < 10^30) h.big

theorem cube : 10^10*D^3*n^2 ≤ r^3 := by
  apply monotone_pow (by decide : 10 ≠ 0)
  have h₁ := Nat.pow_le_pow_left h.lower 3
  have h₂ := Nat.mul_le_mul (Nat.pow_le_pow_right h.factor (by decide : 30 ≤ 42))
    (Nat.pow_le_pow_right h.pos (by decide : 20 ≤ 21))
  linarith only [h₁,h₂,Nat.zero_le (D^30*n^20)]

theorem coarse : 10^10*n^2 ≤ r^3 := by
  have h₁ := Nat.mul_le_mul_right (10^10*n^2) (Nat.one_le_pow 3 D h.factor)
  linarith only [h₁,h.cube]

omit h in
theorem root {x k : ℕ} (hx : 0 < x) (hk : k ≠ 0) : ∃ y : ℕ, 0 < y ∧ x ≤ y^k ∧ y^k ≤ 2^k*x := by
  have hex : ∃ t : ℕ, x ≤ t^k := ⟨x,Nat.le_self_pow hk x⟩
  let y := Nat.find hex
  have hy : x ≤ y^k := Nat.find_spec hex
  have hp : 0 < y := by
    by_contra! hm
    rw [show y = 0 by omega,zero_pow hk] at hy
    omega
  refine ⟨y,hp,hy,?_⟩
  by_cases he : y = 1
  · rw [he,one_pow];exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hl : (y-1)^k < x := lt_of_not_ge (Nat.find_min hex (show y-1 < y by omega))
  exact (Nat.pow_le_pow_left (show y ≤ 2*(y-1) by omega) k).trans
    (by rw [mul_pow];exact Nat.mul_le_mul_left _ hl.le)

theorem rows : ∃ H, 0 < H ∧ 10^10*r ≤ H^4 ∧ H^4 ≤ 10^12*r ∧ H^2 ≤ r := by
  have hp := h.rpos
  obtain ⟨H,hH,hl,hu⟩ := root (by positivity : 0 < 10^10*r) (by decide : 4 ≠ 0)
  refine ⟨H,hH,hl,by linarith,monotone_pow (by decide : 2 ≠ 0) ?_⟩
  linarith only [hu,Nat.mul_le_mul_right r h.big]

end Range

end Tenth

end Views

end Directions
