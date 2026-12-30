/-
Few Directions Project. Apache-2.0.
-/
module

public import CotTrio.BothShape

/-!
# Two mixed lines with the positive diagonal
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

theorem shifted_zero (hs : s+1≠0) (hn : invariant s P≠0)
    (he : quartic s a=(s+1)*P) (hf : quartic s b=(s+1)*P)
    (ha : shift s P a=0) (hb : quadratic s P (shift s P b)=0) (hd : a≠b) :
    a^2+a=s+1 ∧ s^3+s+1=0 := by
  have hj := shift_zero he hn ha
  have hi := quartic_pair hd (he.trans hf.symm)
  have hh : (a+b)^2+(s+1)*(a+b)+1=0 := by
    apply (mul_eq_zero.mp (show (s+1)^2*_=0 from ?_)).resolve_left (pow_ne_zero _ hs)
    unfold quadratic shift at hb
    unfold shift at ha
    grind
  have hk : s*(a+b)+(s+1)=0 := by
    apply (mul_eq_zero.mp (show (s+1)*_=0 from ?_)).resolve_left hs
    grind
  have hs' : (s+1)^3=s^2 := by grind
  refine ⟨?_,by grind⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hs)
  unfold invariant at hj
  unfold shift at ha
  grind

theorem positive_zero (hs : s≠0) (hs' : s+1≠0)
    (hn : invariant s P≠0)
    (he : quartic s a=(s+1)*P) (hf : quartic s b=(s+1)*P)
    (hu : twiced s a=diag s P) (hv : twiced s b=diag s P) 
    (hd : a≠b) :
    (a^2+a=s+1 ∨ b^2+b=s+1) ∧ s^3+s+1=0 := by
  have hδ : shift s P a≠shift s P b := by
    unfold shift
    exact fun h => hd (mul_left_cancel₀ hs' (add_right_cancel h))
  rcases alternative hs he hu with ha|ha <;> rcases alternative hs hf hv with hb|hb
  · exact (hδ (ha.trans hb.symm)).elim
  · exact (shifted_zero hs' hn he hf ha hb hd).imp_left Or.inl
  · exact (shifted_zero hs' hn hf he hb ha (Ne.symm hd)).imp_left Or.inr
  have hq : shift s P a+shift s P b=(s+1)^2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hδ)
    unfold quadratic at ha hb
    grind
  have hi := quartic_pair hd (he.trans hf.symm)
  have h : a+b=s+1 := by
    apply mul_left_cancel₀ hs'
    unfold shift at hq
    grind
  rw [h] at hi
  exact ((pow_ne_zero 3 hs') (by grind)).elim


end Witt

end Cotangent

