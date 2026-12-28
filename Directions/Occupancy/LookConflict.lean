module

public import Directions.Occupancy.LookScale

/-!
# An explicit contradiction for arbitrary linear direction bounds
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views.Scale

variable {D n v r d J H k L T b o u w q : ℕ}


structure Cuts (D n r J H L : ℕ) : Prop where
  jpos : 0 < J
  hpos : 0 < H
  lpos : 0 < L
  room : 4*J + 12*J^2 ≤ n
  saving : 25000*r ≤ J*H^2
  start : 40*D*n ≤ L*r

theorem Params.cuts (p : Params D n r J H k L) : Cuts D n r J H L :=
  ⟨p.jpos,p.hpos,p.lpos,p.room,p.saving,p.start⟩

namespace Cuts

variable (p : Cuts D n r J H L)

include p

theorem split (ho : n ≤ 3*o) (hb : b = o/J+1) :
    o ≤ (J+1)*b ∧ J*(b+4*J) ≤ 2*o := by
  have hp := p.jpos
  have hu := p.room
  have hl : o < b*J := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
  have hh : b*J ≤ o+J := by
    rw [hb,add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self o J) _
  rw [mul_comm (J+1),mul_add b,mul_one,mul_add J,mul_comm J b,show J*(4*J)=4*J^2 by ring]
  omega

theorem after_cuts (hr : 1000 ≤ r) (hd : d ≤ 2*D*n)
    (ht : 495*r*o ≤ 1000*T) (hu : T ≤ u + o*(7+d/L*4)) : 7*r*o ≤ 25*u := by
  have h₁ : 20*(d/L) ≤ r := by
    apply Nat.le_of_mul_le_mul_left _ p.lpos
    have := p.start
    have := Nat.div_mul_le_self d L
    linarith
  have h₂ := Nat.mul_le_mul_right o h₁
  have h₃ := Nat.mul_le_mul_right o hr
  rw [mul_assoc 495] at ht
  rw [mul_add] at hu
  rw [mul_assoc 7 r]
  rw [mul_assoc 20] at h₂
  have he : o*(d/L*4) = 4*(d/L*o) := by ring
  rw [he,mul_comm o 7] at hu
  omega

theorem after_removal (hu : 7*r*o ≤ 25*u) (hq : J*q ≤ 2*o)
    (hw : H^2*u ≤ H^2*w+290*q*r^2) : r*o ≤ 4*w := by
  apply Nat.le_of_mul_le_mul_left _ (by have := p.hpos;have := p.jpos;positivity : 0 < J*H^2)
  have h₁ := Nat.mul_le_mul_right (J*H^2) hu
  have h₂ := Nat.mul_le_mul_left J hw
  have h₃ := Nat.mul_le_mul_right (r^2) hq
  have h₄ := Nat.mul_le_mul_right (r*o) p.saving
  linarith only [h₁,h₂,h₃,h₄,Nat.zero_le (o*r^2)]


end Cuts

variable (p : Params D n r J H k L)

include p

theorem split (ho : n ≤ 3*o) (hb : b = o/J+1) :
    o ≤ (J+1)*b ∧ J*(b+4*J) ≤ 2*o :=
  Cuts.split p.cuts ho hb

theorem after_cuts (hr : 1000 ≤ r) (hd : d ≤ 2*D*n)
    (ht : 495*r*o ≤ 1000*T) (hu : T ≤ u + o*(7+d/L*4)) : 7*r*o ≤ 25*u :=
  Cuts.after_cuts p.cuts hr hd ht hu

theorem after_removal (hu : 7*r*o ≤ 25*u) (hq : J*q ≤ 2*o)
    (hw : H^2*u ≤ H^2*w+290*q*r^2) : r*o ≤ 4*w :=
  Cuts.after_removal p.cuts hu hq hw

theorem impossible (hn : 0 < n) (hr : 0 < r) (ho : n ≤ 3*o)
    (hd : d ≤ 2*D*n) (hw : r*o ≤ 4*w)
    (he : k^2*w^2 ≤ d*(L*L)*(17*H*k^2*r*o + 16*r*o^2 + 13920*k^3*r^2)) : False := by
  let W := 17*H*k^2*r*o + 16*r*o^2 + 13920*k^3*r^2
  let F := k^2*r^4*o^2
  have h₁ : F ≤ 53792*D^3*n^3*W := by
    calc
      _ = k^2*r^2*(r*o)^2 := by unfold F;ring
      _ ≤ k^2*r^2*(4*w)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 2)
      _ = 16*r^2*(k^2*w^2) := by ring
      _ ≤ 16*r^2*(d*(L*L)*W) := Nat.mul_le_mul_left _ he
      _ = 16*W*(d*(L*r)^2) := by ring
      _ ≤ 16*W*(2*D*n*(41*D*n)^2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hd (Nat.pow_le_pow_left p.stop _))
      _ = _ := by ring
  have hh := Nat.mul_le_mul p.high ho
  have h₂ : 20000000*(D^3*n^3*H*k^2*r*o) ≤ 3*F := by
    unfold F
    linarith only [Nat.mul_le_mul_right (k^2*r*o) hh]
  have h₃ : 8000000*(D^3*n^3*r*o^2) ≤ F := by
    unfold F
    linarith only [Nat.mul_le_mul_right (r*o^2) p.left]
  have h₄ : 12000000000*(D^3*n^3*k^3*r^2) ≤ 9*F := by
    unfold F
    have ht := Nat.mul_le_mul p.right (Nat.pow_le_pow_left ho 2)
    linarith only [Nat.mul_le_mul_right (k^2*r^2) ht]
  have h₅ : 0 < F := by
    have := p.kpos
    have : 0 < o := by omega
    unfold F
    positivity
  unfold W at h₁
  unfold F at h₁ h₂ h₃ h₄ h₅
  linarith only [h₁,h₂,h₃,h₄,h₅]

end Views.Scale

end Directions
