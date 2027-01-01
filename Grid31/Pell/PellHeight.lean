/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Pell.PellReduce

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

namespace Pell

namespace Height

variable {x y : ℤ} {a b : ℕ}

theorem add (hx : x.natAbs ≤ a) (hy : y.natAbs ≤ b) : (x+y).natAbs ≤ a+b :=
  (Int.natAbs_add_le _ _).trans (Nat.add_le_add hx hy)

theorem sub (hx : x.natAbs ≤ a) (hy : y.natAbs ≤ b) : (x-y).natAbs ≤ a+b :=
  (Int.natAbs_sub_le _ _).trans (Nat.add_le_add hx hy)

theorem mul (hx : x.natAbs ≤ a) (hy : y.natAbs ≤ b) : (x*y).natAbs ≤ a*b := by
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul hx hy

theorem square (hx : x.natAbs ≤ a) : (x^2).natAbs ≤ a^2 := by
  rw [Int.natAbs_pow]
  exact Nat.pow_le_pow_left hx 2

theorem two : (2:ℤ).natAbs ≤ 2 := le_rfl
theorem four : (4:ℤ).natAbs ≤ 4 := le_rfl

variable {F : Form ℤ} {R : ℕ} {k : ℤ} {p : ℤ × ℤ}

theorem delta (h : F.bounded R) : F.delta.natAbs ≤ 5*R^2 := by
  obtain ⟨ha,hb,hc,_⟩ := h
  exact (sub (square hb) (mul (mul four ha) hc)).trans_eq (by ring)

theorem norm (h : F.bounded R) (hk : k.natAbs ≤ 1) :
    (target F k).natAbs ≤ 96*R^4 := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
  have hl : (lead F k).natAbs ≤ 3*R :=
    (add (add ha (mul hb hk)) (mul hc (square hk))).trans_eq (by ring)
  have h₁ := mul (mul (mul four ha) hc) hf
  have h₂ := mul (mul hb hd) he
  have h₃ := mul ha (square he)
  have h₄ := mul hc (square hd)
  have h₅ := mul (square hb) hf
  have hg : F.disc.natAbs ≤ 8*R^3 :=
    (sub (sub (sub (add h₁ h₂) h₃) h₄) h₅).trans_eq (by ring)
  exact (mul (mul (show (-4:ℤ).natAbs ≤ 4 by decide) hl) hg).trans_eq (by ring)

theorem hor (h : F.bounded R) (hk : k.natAbs ≤ 1) (hr : 1 ≤ R)
    (hx : p.1.natAbs ≤ R) (hy : p.2.natAbs ≤ R) : (horiz F k p).natAbs ≤ 16*R^4 := by
  have ht := delta h
  obtain ⟨ha,hb,hc,hd,he,_⟩ := h
  have h₁ := mul ht (sub hy (mul hk hx))
  have h₂ := sub (mul hb hd) (mul (mul two ha) he)
  have h₃ := mul (sub (mul (mul two hc) hd) (mul hb he)) hk
  apply (add (add h₁ h₂) h₃).trans
  nlinarith only [Nat.pow_le_pow_right hr (show 3 ≤ 4 by decide),
    Nat.pow_le_pow_right hr (show 2 ≤ 4 by decide)]

theorem ver (h : F.bounded R) (hk : k.natAbs ≤ 1) (hr : 1 ≤ R)
    (hx : p.1.natAbs ≤ R) (hy : p.2.natAbs ≤ R) :
    (vert F k p).natAbs ≤ 8*R^2 := by
  obtain ⟨ha,hb,hc,hd,he,_⟩ := h
  have h₁ := mul (add (mul two ha) (mul hb hk)) hx
  have h₂ := mul (add hb (mul (mul two hc) hk)) hy
  apply (add (add (add h₁ h₂) hd) (mul hk he)).trans
  nlinarith only [Nat.pow_le_pow_right hr (show 1 ≤ 2 by decide)]

end Height

variable {F : Form ℤ} {N : ℕ} {k : ℤ} {S : Points}

theorem height64 (hn : 2 ≤ N) : 96*(N^16)^4 ≤ N^128 := by
  rw [← pow_mul,show 16*4 = 64 by decide, show N^128=N^64*N^64 by rw [← pow_add]]
  exact Nat.mul_le_mul_right _ ((show 96 ≤ 2^64 by decide).trans (Nat.pow_le_pow_left hn _))

theorem family_of (h : F.bounded (N^16)) (hn : 2 ≤ N)
    (hδ : F.delta ≠ 0) (hl : lead F k ≠ 0) (hk : k.natAbs ≤ 1)
    (hi : Inside N S) (he : Lies F S) {e D : ℤ} (hd : e^2*D=F.delta)
    (hp : e ≠ 0) (hb : e.natAbs ≤ F.delta.natAbs) :
    Family S (horiz F k) (fun p => e*vert F k p) D (target F k) (N^128) := by
  constructor
  · intro p hs
    have hh := translated F k p (he p hs)
    rw [← hd] at hh
    linear_combination hh
  · intro p hs
    obtain ⟨hx,hx',hy,hy'⟩ := hi p hs
    have hN : N ≤ N^16 := Nat.le_self_pow (by decide) _
    have hx₀ : p.1.natAbs ≤ N^16 := (show p.1.natAbs ≤ N by omega).trans hN
    have hy₀ : p.2.natAbs ≤ N^16 := (show p.2.natAbs ≤ N by omega).trans hN
    have hr : 1 ≤ N^16 := by omega
    have h₁ := Height.hor (p:=p) h hk hr hx₀ hy₀
    have h₂ := Height.mul (hb.trans (Height.delta h)) (Height.ver (p:=p) h hk hr hx₀ hy₀)
    have ht := height64 hn
    exact ⟨h₁.trans ((Nat.mul_le_mul_right _ (show 16 ≤ 96 by decide)).trans ht),
      h₂.trans (by nlinarith only [ht,sq_nonneg ((N^16)^2)])⟩
  intro p _ q _ hx hy
  exact separated_points hδ hl hx (mul_left_cancel₀ hp hy)

end Pell

end Directions.Grid
