/-
Few Directions Project. Apache-2.0.
-/
module

public import Cotangent.WittAxis

/-!
# A second residue for combinations of tangent coordinates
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

structure Next (ρ : Integers →+* κ) (σ : ℂ ≃+* ℂ) (x : ℂ) (a b c : κ) : Prop where
  first : Jet ρ σ x a b
  next : Jet ρ σ (delta σ x) b c

namespace Next

variable {a b c d e f : κ}

def mul₁ (a b d e : κ) := a^2*e+d^2*b+a^2*d^2
def mul₂ (a b c d e f : κ) :=
  (b*e)^2 + a^4*f + d^4*c + a^4*d^4 + (a^2*e)^2 + (d^2*b)^2 +
  a^2*e*(d^2*b) + (a^2*e+d^2*b)*(a^2*d^2)

theorem two : Jet ρ σ 2 0 1 := by
  have h := (Jet.one (ρ:=ρ) (σ:=σ)).add Jet.one
  rwa [one_add_one_eq_two,one_add_one_eq_two,Witt.two (κ:=κ),one_mul,zero_add] at h

omit [CharP κ 2] in
theorem one : Next ρ σ 1 1 1 1 := by
  have h : delta σ 1=1 := by simp [delta]
  exact ⟨Jet.one,by rw [h];exact Jet.one⟩

theorem add (ha : Next ρ σ x a b c) (hb : Next ρ σ y d e f) :
    Next ρ σ (x+y) (a+d) (b+e+a*d)
      (c+f+b*e+(0-a^2*e-d^2*b+a^2*d^2)+(b+e)*(a*d)) := by
  refine ⟨ha.first.add hb.first,?_⟩
  rw [delta_add]
  exact (ha.next.add hb.next).add (ha.first.mul hb.first)

theorem sub (ha : Next ρ σ x a b c) (hb : Next ρ σ y d e f) :
    Next ρ σ (x-y) (a-d) (b-e-a*d+d^2)
      (c+f+b*e+e^2+mul₁ a b d e+(b+e)*a*d+(a*d)^2+d^4+(b+e+a*d)*d^2) := by
  refine ⟨ha.first.sub hb.first,?_⟩
  rw [delta_sub,sq y]
  have H := ((ha.next.sub hb.next).sub (ha.first.mul hb.first)).add (hb.first.mul hb.first)
  convert H using 1
  · grind
  unfold mul₁
  grind

theorem mul (ha : Next ρ σ x a b c) (hb : Next ρ σ y d e f) :
    Next ρ σ (x*y) (a*d) (mul₁ a b d e) (mul₂ a b c d e f) := by
  constructor
  · convert ha.first.mul hb.first using 1
    unfold mul₁
    grind
  rw [delta_mul,sq x,sq y]
  have h := ha.first.mul ha.first
  have k := hb.first.mul hb.first
  have H := (((two.mul (ha.next.mul hb.next)).sub (h.mul hb.next)).sub
    (k.mul ha.next)).add (h.mul k)
  convert H using 1
  · unfold mul₁
    grind
  unfold mul₂
  grind

end Next

theorem positive.second (h : positive σ x) (ha : Red ρ x a₀) :
    Next ρ σ x a₀ (a₀^3) (a₀^8+a₀^7+a₀^6) := by
  have u := h.jet ha
  have v := h.moved.jet u.moved
  constructor
  · convert u using 1
    ring
  rw [show delta σ x=_ from h]
  convert u.mul v using 1 <;> grind

theorem negative.second (h : negative σ x) (ha : Red ρ x a₀) :
    Next ρ σ x a₀ (a₀^4+a₀^3+a₀^2) (a₀^12+a₀^5+a₀^4) := by
  have u := h.jet ha
  have v := h.moved.jet u.moved
  constructor
  · convert u using 1
    grind
  rw [show delta σ x=_ from h]
  convert (((u.mul u).sub u).add Jet.one).mul v using 1 <;> grind

end Witt

end Cotangent
