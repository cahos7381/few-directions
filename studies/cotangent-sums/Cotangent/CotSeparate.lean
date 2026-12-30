/-
Few Directions Project. Apache-2.0.
-/
module

public import Cotangent.CotSigns

/-!
# When both diagonals occur there is at most one mixed line
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Cotangent

open Chord Polar
variable {p x y z w t u v a b c : ℂ} {V : Finset ℂ} {m h n j : ℕ}

namespace Witt
open Reduction
variable {κ : Type} [Field κ] [CharP κ 2] {ρ : Integers →+* κ}
variable {σ : ℂ ≃+* ℂ}
variable {a₀ b₀ c₀ d₁ e₀ v₀ w₀ s₀ t₀ : κ}

theorem shift_zero (h : quartic s₀ a₀=(s₀+1)*t₀) (hn : invariant s₀ t₀≠0)
    (he : shift s₀ t₀ a₀=0) : invariant s₀ t₀=(s₀+1)^3 := by
  apply mul_left_cancel₀ hn
  unfold invariant
  unfold quartic at h
  unfold shift at he
  grind

theorem separated_shift (hs : s₀+1≠0) (ht : test s₀ t₀=0) (hn : invariant s₀ t₀≠0)
    (he : quartic s₀ a₀=(s₀+1)*t₀) (hf : quartic s₀ b₀=(s₀+1)*t₀)
    (ha : shift s₀ t₀ a₀=0) (hb : quadratic s₀ t₀ (shift s₀ t₀ b₀)=0) (hd : a₀≠b₀) :
    False := by
  have hj := shift_zero he hn ha
  have hi := quartic_pair hd (he.trans hf.symm)
  have hh : (a₀+b₀)^2+(s₀+1)*(a₀+b₀)+1=0 := by
    apply (mul_eq_zero.mp (show (s₀+1)^2*_=0 from ?_)).resolve_left (pow_ne_zero _ hs)
    unfold quadratic shift at hb
    unfold shift at ha
    grind
  have hk : s₀*(a₀+b₀)+(s₀+1)=0 := by
    apply (mul_eq_zero.mp (show (s₀+1)*_=0 from ?_)).resolve_left hs
    grind
  have hs' : (s₀+1)^3=s₀^2 := by grind
  have hu : (s₀^3+1)^4=0 := by
    unfold test at ht
    rw [hj,hs'] at ht
    have h0 : s₀≠0 := by intro h;rw [h] at hs';norm_num at hs'
    have h6 : s₀^6+1=0 := by
      apply (mul_eq_zero.mp (show s₀^6*_=0 from ?_)).resolve_left (pow_ne_zero _ h0)
      grind
    grind
  have hv : s₀^3+1=0 := eq_zero_of_pow_eq_zero hu
  grind

theorem single_mixed (hs : s₀≠0) (hs' : s₀+1≠0) (ht : test s₀ t₀=0)
    (hn : invariant s₀ t₀≠0)
    (he : quartic s₀ a₀=(s₀+1)*t₀) (hf : quartic s₀ b₀=(s₀+1)*t₀)
    (hu : twiced s₀ a₀=diag s₀ t₀) (hv : twiced s₀ b₀=diag s₀ t₀) : a₀=b₀ := by
  by_contra hd
  have hδ : shift s₀ t₀ a₀≠shift s₀ t₀ b₀ := by
    unfold shift
    exact fun h => hd (mul_left_cancel₀ hs' (add_right_cancel h))
  rcases alternative hs he hu with ha|ha <;> rcases alternative hs hf hv with hb|hb
  · exact hδ (ha.trans hb.symm)
  · exact separated_shift hs' ht hn he hf ha hb hd
  · exact separated_shift hs' ht hn hf he hb ha (Ne.symm hd)
  have hq : shift s₀ t₀ a₀+shift s₀ t₀ b₀=(s₀+1)^2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hδ)
    unfold quadratic at ha hb
    grind
  have hi := quartic_pair hd (he.trans hf.symm)
  have h : a₀+b₀=s₀+1 := by
    apply mul_left_cancel₀ hs'
    unfold shift at hq
    grind
  rw [h] at hi
  exact (pow_ne_zero 3 hs') (by grind)

end Witt

end Cotangent
