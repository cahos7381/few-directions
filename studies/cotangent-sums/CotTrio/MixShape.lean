/-
Few Directions Project. Apache-2.0.
-/
module

public import CotTrio.PosShape
public import CotTrio.NegImpossible

/-!
# The exceptional fifth roots in a triple of mixed lines
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cotangent
open Chord Polar

variable {p x y z w t u v : ℂ} {V : Finset ℂ} {m h n j : ℕ}

namespace Witt
open Reduction
variable {κ : Type} [Field κ] [CharP κ 2] {ρ : Integers →+* κ}
variable {σ : ℂ ≃+* ℂ}
variable {a b c d e f s r q U T J P : κ}

def factor (s : κ) := s^3*(s+1)^9*(pent s)^2

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000 in
theorem third_unshifted (ha : theta s a=0) :
    third s a=factor s*(a^2+a)+s^20+s^15+s^12+s^11+s^9+s^8+s^6 := by
  unfold theta at ha
  unfold third factor pent
  grind (ringSteps := 800000)

set_option maxHeartbeats 1800000 in
theorem third_shifted (ha : theta s (a+1)=0) :
    third s a=factor s*(a^2+a)+s^20+s^15+s^14+s^13+s^10+s^6+s^5+s^4+1 := by
  unfold theta at ha
  unfold third factor pent
  grind (ringSteps := 800000)

theorem forced_pent (hs : s≠0) (hs' : s+1≠0)
    (ha : a≠0) (ha' : a≠1) (hb : b≠0) (hb' : b≠1) (hd : a≠b)
    (he : quartic s a=(s+1)*P) (hf : quartic s b=(s+1)*P)
    (ht : P=0 ∨ P+s+1=0) (hw : third s a=third s b) : pent s=0 := by
  have h : factor s*(a^2+a)=factor s*(b^2+b) := by
    rcases zero_either he ha ha' ht with ⟨h₁,h₁'⟩|⟨h₁,h₁'⟩ <;>
      rcases zero_either hf hb hb' ht with ⟨h₂,h₂'⟩|⟨h₂,h₂'⟩
    · rw [third_unshifted h₁',third_unshifted h₂'] at hw
      linear_combination hw
    · exact (hs' (h₂.symm.trans h₁)).elim
    · exact (hs' (h₁.symm.trans h₂)).elim
    rw [third_shifted h₁',third_shifted h₂'] at hw
    linear_combination hw
  by_contra hn
  have hu := mul_left_cancel₀ (show factor s≠0 from
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ hs')) (pow_ne_zero _ hn)) h
  have hm : a+b=1 := by apply mul_left_cancel₀ (sub_ne_zero.mpr hd);grind
  have hv := quartic_pair hd (he.trans hf.symm)
  rw [hm] at hv
  exact (pow_ne_zero 2 hs') (by grind)

theorem theta_root (hs : pent s=0) (hr : theta s a=0) (hu : theta s b=0)
    (hv : theta s c=0) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    a=s^4+s+1 ∨ b=s^4+s+1 ∨ c=s^4+s+1 := by
  let r := s^4+s+1
  have h : theta s r=0 := by unfold theta r;unfold pent at hs;grind
  have f {x} (hx : theta s x=0) (hn : x≠r) : x^2+r*x+(r^2+s)=0 := by
    apply (mul_eq_zero.mp (show (x-r)*_=0 from ?_)).resolve_left (sub_ne_zero.mpr hn)
    unfold theta at hx h
    grind
  by_contra! he
  have g {x} (hx : theta s x=0) (hn : x≠r) : 1*x^2+r*x+(r^2+s)=0 := by rw [one_mul];exact f hx hn
  exact one_ne_zero (Grid.quadratic_vanish hab hac hbc (g hr he.1) (g hu he.2.1) (g hv he.2.2)).1

end Witt

end Cotangent
