/-
Few Directions Project. Apache-2.0.
-/
module

public import Cotangent.CotFifth

/-!
# The third residue of a mixed line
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

def third (s b : κ) :=
  b^32 + b^28 + b^24 + b^20 + b^16*s^4 +
  b^16*s + b^16 + b^15*s^4 + b^15*s^3 + b^15*s^2 +
  b^15*s + b^14*s^5 + b^14*s^2 + b^13*s^6 + b^13*s^4 +
  b^12*s^8 + b^12*s^7 + b^12*s^4 + b^12*s + b^11*s^4 +
  b^11*s^3 + b^11*s^2 + b^11*s + b^10*s^5 + b^10*s^2 +
  b^10*s + b^9*s^6 + b^9*s^4 + b^9*s^2 + b^9*s +
  b^8*s^8 + b^8*s^7 + b^8*s^5 + b^8*s^4 + b^8*s^2 +
  b^8*s + b^7*s^8 + b^7*s^6 + b^7*s^5 + b^7*s^4 +
  b^7*s^2 + b^7*s + b^6*s^9 + b^6*s^7 + b^6*s^6 +
  b^6*s^5 + b^6*s^4 + b^5*s^10 + b^5*s^8 + b^5*s^7 +
  b^5*s^6 + b^4*s^16 + b^4*s^11 + b^4*s^7 + b^4*s^5 +
  b^3*s^11 + b^3*s^7 + b^2*s^12 + b*s^11 + b*s^10 +
  s^20 + s^16 + s^14 + s^13 + s^12

set_option maxHeartbeats 1200000 in
theorem mixed_third (hx : Red ρ x a₀) (hy : Red ρ y b₀)
    (hu : positive σ x) (hv : negative σ y) :
    Red ρ (delta σ (delta σ (delta σ (x+y)))) (third (a₀+b₀) b₀) := by
  have h := hu.second hx
  have k := hv.second hy
  have h' := hu.moved.second h.first.moved
  have k' := hv.moved.second k.first.moved
  have u := h.mul h'
  have v := (((k.mul k).sub k).add Next.one).mul k'
  have j := (u.add v).add (h.mul k)
  rw [delta_add,show delta σ x=_ from hu,show delta σ y=_ from hv]
  convert j.next.change using 1
  unfold third Next.mul₁ Next.mul₂
  grind (ringSteps := 500000)

end Witt

end Cotangent
