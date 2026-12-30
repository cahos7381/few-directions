/-
Few Directions Project. Apache-2.0.
-/
module

public import CotTrio.Trichotomy

/-!
# Powers of the two distinguished circle points in the residue field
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

theorem lift_pos (hm : Odd m) (hx : x^m=1) (hr : Red ρ x 1) : x=1 := by
  have hh : 0<2*m := by obtain ⟨n,hn⟩ := hm;omega
  have hu : x∈roots (2*m) := by rw [mem_roots hh,mul_comm,pow_mul,hx,one_pow]
  have hv : Red ρ x (residue ρ hh x) := by
    rw [residue_root hh hu]
    exact Red.integral (ρ:=ρ) (lift hh hu)
  have he := separation (ρ:=ρ) hm hh hu (one_mem_roots hh)
    ((hv.unique hr).trans (residue_one hh).symm)
  exact he.resolve_right (fun e => by rw [e,hm.neg_pow,one_pow] at hx;norm_num at hx)

theorem lift_neg (hm : Odd m) (hx : x^m= -1) (hr : Red ρ x 1) : x= -1 := by
  have hi : Red ρ (-x) 1 := by simpa using Red.neg_one.mul hr
  exact neg_eq_iff_eq_neg.mp (lift_pos hm (by rw [hm.neg_pow,hx,neg_neg]) hi)

omit [CharP κ 2] in
theorem back (ha : a≠0) (h : Red ρ (axis x) a) :
    ∃ c : κ, Red ρ x c ∧ a*(1-c)=1 := by
  refine ⟨1-a⁻¹,?_,by rw [sub_sub_cancel,mul_inv_cancel₀ ha]⟩
  have ht := Red.one.sub (h.inv ha)
  simpa [axis] using ht

theorem reciprocal_pair (h₁ : a+b=s) (h₂ : b^2+b=s+1)
    (hu : a*(1-c)=1) (hv : b*(1-d)=1) :
    c*d^2=1 := by grind

theorem ninth (h : b^2+b=s+1) (hs : s^3+s+1=0) (hv : b*(1-d)=1) :
    d^9=1 ∧ d^3≠1 := by grind

theorem fifteenth (h : b^2+b=s+1) (hs : s^4+s+1=0) (hv : b*(1-d)=1) :
    d^15=1 ∧ d^3≠1 ∧ d^5≠1 := by grind

theorem five_four (h₁ : a+b=s) (h₂ : b=s^4+s+1 ∨ b=s^4+s)
    (hs : pent s=0) (hu : a*(1-c)=1) (hv : b*(1-d)=1) :
    c^5=d ∧ d^3=1 ∧ d^2≠1 ∧ c^3≠1 := by
  unfold pent at hs
  rcases h₂ with h₂|h₂ <;> grind

end Witt

end Cotangent
