module

public import Directions.Occupancy.TenthColumns

/-!
# Simultaneous choice of all integer parameters for the sweep
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

namespace Tenth

variable {D v n r o d q J H K L U T w : ℕ}

structure Params (D n r J H K L : ℕ) : Prop extends Scale.Cuts D n r J H L where
  jbound : n ≤ 16*J^2
  stop : L*r ≤ 41*D*n
  cap : H^2 ≤ r
  low : 10^10*r ≤ H^4
  high : H^4 ≤ 10^12*r
  kpos : 0 < K
  columns : r^4 ≤ n*K^9
  bound : n*K^9 ≤ 512*r^4

theorem parameters (h : Range D n r) : ∃ J H K L, Params D n r J H K L := by
  have hr := h.rpos
  have hn := h.pos
  have hd := h.factor
  obtain ⟨J,hj,h₁,h₂⟩ := Scale.integer_level (show 10^13 ≤ n by have := h.le; have := h.big;omega)
  obtain ⟨H,hp,hl,hu,hc⟩ := h.rows
  obtain ⟨K,hk,h₃,h₄⟩ := h.columns
  let L := 40*D*n/r+1
  refine ⟨J,H,K,L,⟨by omega,hp,Nat.succ_pos _,h₁,?_,?_⟩,h₂,?_,hc,hl,hu,hk,h₃,h₄⟩
  · apply monotone_pow (by decide : 2 ≠ 0)
    linarith only [Nat.mul_le_mul_right r (h.le.trans h₂),Nat.mul_le_mul_left (J^2) hl]
  · exact ((Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self (40*D*n/r))).le
  unfold L
  linarith only [Nat.div_mul_le_self (40*D*n) r,h.le.trans (Nat.le_mul_of_pos_left n hd)]

theorem size (h : Range D n r) (p : Params D n r J H K L)
    (ho : o ≤ n) (hq : J*q ≤ 2*o) : Scene.Size r o q H K := by
  have h₁ : q^2 ≤ 64*n := by
    apply Nat.le_of_mul_le_mul_left _ h.pos
    have h₂ := Nat.mul_le_mul_right (q^2) p.jbound
    have h₃ := Nat.pow_le_pow_left (hq.trans (Nat.mul_le_mul_left 2 ho)) 2
    linarith only [h₂,h₃]
  exact ⟨p.hpos,p.kpos,p.cap,h.narrow p.columns p.high,h.short p.columns p.high p.cap,
    (Nat.mul_le_mul_right _ ho).trans p.bound,h.upper p.bound,h.loss p.bound p.low h₁⟩

theorem impossible (h : Range D n r) (p : Params D n r J H K L) (ho : n ≤ 3*o)
    (hd : d ≤ 2*D*n) (hw : r*o ≤ 4*w)
    (he : K^5*w^2 ≤ d*(L*L)*(K^5*r*o+6*10^12*r^4)) : False := by
  let W := K^5*r*o+6*10^12*r^4
  let F := K^5*r^4*o^2
  have h₁ : F ≤ 53792*D^3*n^3*W := by
    calc
      _ = K^5*r^2*(r*o)^2 := by unfold F;ring
      _ ≤ K^5*r^2*(4*w)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 2)
      _ = 16*r^2*(K^5*w^2) := by ring
      _ ≤ 16*r^2*(d*(L*L)*W) := Nat.mul_le_mul_left _ he
      _ = 16*W*(d*(L*r)^2) := by ring
      _ ≤ 16*W*(2*D*n*(41*D*n)^2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hd (Nat.pow_le_pow_left p.stop _))
      _ = _ := by ring
  have h₂ := Nat.mul_le_mul_right (K^5*r*o) (Nat.mul_le_mul h.cube ho)
  have h₃ := Nat.mul_le_mul_right (r^4) (Nat.mul_le_mul (h.wide p.columns) (Nat.pow_le_pow_left ho 2))
  have h₄ : 0 < F := by
    have := p.kpos
    have := h.rpos
    have hn := h.pos
    have : 0 < o := by omega
    unfold F
    positivity
  unfold W F at h₁
  unfold F at h₄
  linarith only [h₁,h₂,h₃,h₄]

end Tenth

end Views

end Directions
