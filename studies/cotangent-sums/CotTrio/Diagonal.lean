/-
Few Directions Project. Apache-2.0.
-/
module

public import Cotangent

/-!
# Third differences on the diagonal sign classes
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

def posThird (s r : κ) :=
  s^20 + s^16 + s^14 + s^13 + s^12*r^4 + s^12 +
  s^10*r^2 + s^10*r + s^9*r^2 + s^9*r + s^8*r^3 + s^8*r^2 +
  s^7*r^3 + s^7*r^2 + s^6*r^3 + s^5*r^4 + s^5*r^3 + s^4*r^8 +
  s^4*r^4 + s^4*r^3 + s^3*r^5 + s^3*r^4 + s^3*r^3 + s^2*r^6 +
  s^2*r^5 + s^2*r^4 + s*r^7 + s*r^5 + r^8 + r^7 +
  r^6 + r^5 + r^4

def negThird (s r : κ) :=
  s^32 + s^28 + s^24 + s^20*r^4 + s^20 + s^18 +
  s^17 + s^16*r + s^14*r^2 + s^14*r + s^13*r^3 + s^12*r^3 +
  s^12*r^2 + s^11 + s^10*r^4 + s^10*r^2 + s^9*r^4 + s^9*r^2 +
  s^9 + s^8*r^8 + s^8*r^5 + s^8*r^4 + s^8*r^2 + s^8 +
  s^7*r + s^6*r^6 + s^6*r^5 + s^6*r^3 + s^6*r^2 + s^6*r +
  s^5*r^7 + s^5*r^2 + s^4*r^12 + s^4*r^8 + s^4*r^7 + s^4*r^6 +
  s^4*r^5 + s^4*r^3 + s^4*r^2 + s^3*r^4 + s^2*r^6 + s^2*r^5 +
  r^12 + r^6 + r^4

set_option maxHeartbeats 1400000 in
theorem plus_third (hx : Red ρ x a) (hy : Red ρ y b) (hu : positive σ x) (hv : positive σ y) :
    Red ρ (delta σ (delta σ (delta σ (x+y)))) (posThird (a+b) (a*b)) := by
  have h := hu.second hx
  have k := hv.second hy
  have h' := hu.moved.second h.first.moved
  have k' := hv.moved.second k.first.moved
  have j := ((h.mul h').add (k.mul k')).add (h.mul k)
  rw [delta_add,show delta σ x=_ from hu,show delta σ y=_ from hv]
  convert j.next.change using 1
  unfold posThird Next.mul₁ Next.mul₂
  grind (ringSteps := 500000)

set_option maxHeartbeats 1400000 in
theorem minus_third (hx : Red ρ x a) (hy : Red ρ y b) (hu : negative σ x) (hv : negative σ y) :
    Red ρ (delta σ (delta σ (delta σ (x+y)))) (negThird (a+b) (a*b)) := by
  have h := hu.second hx
  have k := hv.second hy
  have h' := hu.moved.second h.first.moved
  have k' := hv.moved.second k.first.moved
  have u := (((h.mul h).sub h).add Next.one).mul h'
  have v := (((k.mul k).sub k).add Next.one).mul k'
  have j := (u.add v).add (h.mul k)
  rw [delta_add,show delta σ x=_ from hu,show delta σ y=_ from hv]
  convert j.next.change using 1
  unfold negThird Next.mul₁ Next.mul₂
  grind (ringSteps := 500000)

namespace Pencil
variable (o : Pencil ρ σ p m)

theorem first_third (hx : x∈o.part 1 1) :
    Red ρ (delta σ (delta σ (delta σ o.D))) (posThird o.s (o.v x*o.v (partner p x))) := by
  obtain ⟨hx,h₁,h₂⟩ := mem_cell.mp hx
  have hy := (o.involution x hx).1
  have he := plus_third (o.reduced _ hx) (o.reduced _ hy) (o.pos _ hx h₁) (o.pos _ hy h₂)
  rwa [o.sum _ hx,o.scalar _ hx] at he

theorem second_third (hx : x∈o.part (-1) (-1)) :
    Red ρ (delta σ (delta σ (delta σ o.D))) (negThird o.s (o.v x*o.v (partner p x))) := by
  obtain ⟨hx,h₁,h₂⟩ := mem_cell.mp hx
  have hy := (o.involution x hx).1
  have he := minus_third (o.reduced _ hx) (o.reduced _ hy) (o.neg _ hx h₁) (o.neg _ hy h₂)
  rwa [o.sum _ hx,o.scalar _ hx] at he

end Pencil

end Witt

end Cotangent

