module

public import Directions.Occupancy.RichRange

/-!
# Simultaneous row, cut, and incidence parameters
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

variable {I : Finset ℕ} {R : ℕ → Finset Key} {q n k j i L H T U : ℕ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {l : ℂ}


variable {D : Finset ℝ} {P S O X Y Z : Finset ℂ} {z u : Coeff}
    {B : ℕ → Finset ℂ} {Q : ℕ × ℂ → Coeff} {A : ℕ × ℂ → Finset ℂ}
    {a : Scene S P D} {b : Table I R n q}
    {C o V p' r s w m c d J K M N W j' s' v x y t g α β γ μ : ℕ}

namespace Rich


structure Params (C n r K H J L c : ℕ) : Prop extends Views.Scale.Cuts C n r K H L where
  root : n ≤ 16*K^2
  stop : L*r ≤ 41*C*n
  cap : H^2 ≤ r
  thick : c ≤ J
  order : r^2 ≤ divisor C*n*J
  max : divisor C*n*J ≤ 2*r^2

namespace Range
variable (h : Range s α β c C n r)
include h

theorem parameters : ∃ K H J L, Params C n r K H J L c := by
  have hr : 0<r := by have := h.big;omega
  obtain ⟨K,hk,h₁,h₂⟩ := Views.Scale.integer_level
    (show 10^13 ≤ n by have := h.le;have := h.big;omega)
  obtain ⟨H,hp,hl,hc⟩ := h.rows
  obtain ⟨J,hj,ht,hu⟩ := h.threshold
  let L := 40*C*n/r+1
  refine ⟨K,H,J,L,⟨by omega,hp,Nat.succ_pos _,h₁,?_,?_⟩,h₂,?_,hc,hj,ht,hu⟩
  · apply Tenth.monotone_pow (by decide : 2 ≠ 0)
    linarith only [Nat.mul_le_mul_right r (h.le.trans h₂),Nat.mul_le_mul_left (K^2) hl]
  · exact ((Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self (40*C*n/r))).le
  unfold L
  linarith only [Nat.div_mul_le_self (40*C*n) r,h.le.trans (Nat.le_mul_of_pos_left n h.factor)]

theorem leading (p : Params C n r K H J L c) :
    c^s*n^β ≤ J^s*r^(2*α) := by
  have hp := h.base
  have hn := h.pos
  have hd : 0 < divisor C := by omega
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.mul_pos hd hn) s)
  calc
    _ = (divisor C*c)^s*n^(s+β) := by simp only [mul_pow,pow_add];ring
    _ ≤ r^(2*s+2*α) := h.main
    _ = (r^2)^s*r^(2*α) := by rw [pow_add,pow_mul]
    _ ≤ (divisor C*n*J)^s*r^(2*α) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left p.order _)
    _ = _ := by rw [mul_pow (divisor C*n) J];ring

theorem lower_order (p : Params C n r K H J L c) :
    64*c^3*n^3 ≤ J^5*r^2 := by
  have hd : 64 ≤ divisor C := le_trans (by decide) h.base
  have hp : 0 < divisor C := by omega
  have cp : 0 < c := by have := h.min;omega
  have hx : 64*c^3*(divisor C)^5 ≤ (divisor C*c)^8 := by
    rw [mul_pow,mul_right_comm]
    apply Nat.mul_le_mul _ (Nat.pow_le_pow_right cp (by decide))
    exact (Nat.mul_le_mul_right _ hd).trans (by
      rw [←pow_succ'];exact Nat.pow_le_pow_right hp (by decide))
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.mul_pos hp h.pos) 5)
  calc
    _ = 64*c^3*(divisor C)^5*n^8 := by ring
    _ ≤ (divisor C*c)^8*n^8 := Nat.mul_le_mul_right _ hx
    _ = ((divisor C*c)^2*n^2)^4 := by ring
    _ ≤ (r^3)^4 := Nat.pow_le_pow_left h.cube 4
    _ = (r^2)^5*r^2 := by ring
    _ ≤ (divisor C*n*J)^5*r^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left p.order _)
    _ = _ := by ring

end Range


namespace Range
variable (h : Range s α β c C n r)
include h

theorem selection (p : Params C n r K H J L c) (ho : o ≤ n) (hq : K*q ≤ 2*o) :
    Scale s α β c o q r H J := by
  have h₁ : q^2 ≤ 64*o := by
    apply Nat.le_of_mul_le_mul_left _ h.pos
    have h₂ := Nat.mul_le_mul_right (q^2) p.root
    have h₃ := Nat.pow_le_pow_left hq 2
    linarith only [h₂,h₃,Nat.mul_le_mul_right o ho]
  refine ⟨h.exp,h.pow,h.min,p.thick,h₁.trans (Nat.mul_le_mul_right _ (by decide)),p.cap,p.hpos,
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ho β)).trans (h.leading p),?_⟩
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ho _))
    (h₁.trans (Nat.mul_le_mul_left _ ho)))
  convert h.lower_order p using 1
  ring

theorem impossible (p : Params C n r K H J L c) (ho : n ≤ 3*o)
    (hd : d ≤ 2*C*n) (hw : r*o ≤ 4*w)
    (he : w^2 ≤ d*(L*L)*(r*o+3200002*J*r^2)) : False := by
  let W := r*o+3200002*J*r^2
  let M := r^4*o^2
  have h₁ : M ≤ 53792*C^3*n^3*W := by
    calc
      _ = r^2*(r*o)^2 := by unfold M;ring
      _ ≤ r^2*(4*w)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 2)
      _ = 16*r^2*w^2 := by ring
      _ ≤ 16*r^2*(d*(L*L)*W) := Nat.mul_le_mul_left _ he
      _ = 16*W*(d*(L*r)^2) := by ring
      _ ≤ 16*W*(2*C*n*(41*C*n)^2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hd (Nat.pow_le_pow_left p.stop _))
      _ = _ := by ring
  have hc : divisor C*n^2 ≤ r^3 := by
    have ht : divisor C ≤ divisor C*c := Nat.le_mul_of_pos_right _ (by have := h.min;omega)
    exact (Nat.mul_le_mul_right _ (ht.trans (Nat.le_self_pow (by decide : 2≠0) _))).trans h.cube
  have h₂ := Nat.mul_le_mul_right (r*o) (Nat.mul_le_mul hc ho)
  have h₃ := Nat.mul_le_mul_right (r^2) (Nat.mul_le_mul p.max (Nat.pow_le_pow_left ho 2))
  have h₄ : 0 < M := by
    have : 0<r := by have := h.big;omega
    have : 0<o := by have := h.pos;omega
    unfold M
    positivity
  unfold W M at h₁
  unfold M at h₄
  unfold divisor at h₂ h₃
  linarith only [h₁,h₂,h₃,h₄]

end Range

end Rich

end Views

end Directions
