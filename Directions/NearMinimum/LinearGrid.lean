module

public import Directions.Occupancy.SmallAxis

/-!
# The two packing estimates with a variable direction ratio
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound

open Grid Strips

variable {P A : Finset ℂ} {D a z r t b : ℕ} {U V : Finset ℝ}

/-- A large core on a conic. The chord count is kept in the bounds
instead of replacing it everywhere by a multiple of the ambient size. -/
structure Size (D a z : ℕ) : Prop where
  factor : 2 ≤ D
  large : 6000000*D^7 ≤ a
  lower : a ≤ 2*z
  upper : z ≤ 2*D*a

namespace Size

variable (h : Size D a z)

include h

theorem pos : 0 < D := by have := h.factor;omega

theorem giant : 6000000 ≤ a := by
  have := Nat.one_le_pow 7 D h.pos
  have := h.large
  omega

theorem span : 3000000*D^2 ≤ z := by
  have := Nat.pow_le_pow_right h.pos (by decide : 2 ≤ 7)
  have := h.large
  have := h.lower
  omega

theorem segment (hu : U.card ≤ z)
    (hs : a*a*(t-(8*(U.card/(96*D^2)+1)+5))*2 ≤
      U.card*U.card*((96*D^2)*(96*D^2))*12) :
    8*D^2*t ≤ z := by
  let w := t-(8*(U.card/(96*D^2)+1)+5)
  have hw : 48*D^2*w ≤ z := by
    have := h.giant
    have hp : 0 < a := by omega
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < a*a)
    have h₁ := Nat.mul_le_mul hu (hu.trans h.upper)
    have h₂ := Nat.mul_le_mul_right (D^4*12*96^2) h₁
    have h₃ := Nat.mul_le_mul_right (z*a) h.large
    change a*a*w*2 ≤ _ at hs
    linarith only [Nat.mul_le_mul_left (24*D^2) hs, Nat.mul_le_mul_left (24*D^2) h₂,
      h₃,Nat.zero_le (D^7*z*a)]
  have he := (Nat.div_mul_le_self U.card (96*D^2)).trans hu
  have hx : t ≤ w+8*(U.card/(96*D^2)+1)+5 := by unfold w;omega
  have h₁ := Nat.mul_le_mul_left (8*D^2) hx
  linarith only [h₁,hw,he,h.span,Nat.zero_le (D^2)]

end Size


theorem Size.chord {ι : Type*} {I : Finset ι} {R : ι → Pt → Prop} (h : Size D a z)
    (hi : I.card = a*b) (hb : 0 < b) (hb' : b ≤ a)
    (hu : U.card ≤ z) (hv : V.card ≤ 9*D^2*b)
    (hf : Family I R U V r) (ht : t ≤ r+3) : 8*D*t ≤ z := by
  let L := 32*D
  let K := 1024*D^3
  let s := r - (U.card/L+3+(V.card/K+1)*2)
  have hd := h.pos
  have hl : 0 < L := by unfold L;positivity
  have hk : 0 < K := by unfold K;positivity
  have hs : 20*D*s ≤ z := by
    by_cases hn : U.card/L+3+(V.card/K+1)*2 ≤ r
    · have ha : 0 < a := by have := h.giant;omega
      have h₁ := graphs hl hk hf.hits hf.curve (s := s)
        (by unfold s;omega) hf.pair
      rw [hi] at h₁
      have h₂ := Nat.mul_le_mul_right (L*K*2) (Nat.mul_le_mul hu hv)
      have h₃ := Nat.mul_le_mul_right (z*b) h.large
      unfold L K at h₁ h₂
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < a*b)
      linarith only [Nat.mul_le_mul_left (10*D) h₁,Nat.mul_le_mul_left (10*D) h₂,
        h₃,Nat.zero_le (D^7*z*b)]
    rw [show s = 0 by unfold s;omega,mul_zero]
    exact Nat.zero_le _
  have he := (Nat.div_mul_le_self U.card L).trans hu
  have hV : (V.card/K)*1024*D ≤ 18*z := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < D^2)
    have h₁ := (Nat.div_mul_le_self V.card K).trans hv
    have h₂ := Nat.mul_le_mul_left (9*D^2) (hb'.trans h.lower)
    unfold K at *
    linarith only [h₁,h₂]
  have hh : t ≤ s + (U.card/L+3+(V.card/K+1)*2)+3 := by unfold s;omega
  have hx := Nat.mul_le_mul_left (8*D) hh
  unfold L at he hx
  have h₁ : 3000000*D ≤ z := by
    have := Nat.pow_le_pow_right hd (by decide : 1 ≤ 2)
    rw [pow_one] at this
    have := h.span
    omega
  linarith only [hs,he,hV,hx,h₁,Nat.zero_le D]

end LinearBound

end Directions
