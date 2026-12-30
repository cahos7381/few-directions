/-
Few Directions Project. Apache-2.0.
-/
module

public import CotTrio.Diagonal

/-!
# Normalized mixed roots and the product equation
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

def psi (s q : κ) := (s+1)^4*q^2+s^2*(s+1)^2*q+s^6+s^12
def four (s q w : κ) := w^4+s*w^2+s*(s+1)*w+q*(q+s+1)
def depth (s q w : κ) := s*w^2*(w^2+(s+1)*w+s+q)

theorem moved_four (hu : P=(s+1)*U) (hq : q=U^2+U)
    (h : quartic s b=(s+1)*P) : four s q (b+U)=0 := by
  unfold four
  unfold quartic at h
  grind

theorem moved_depth (hs : s+1≠0) (hu : P=(s+1)*U) (hq : q=U^2+U)
    (h : quartic s b=(s+1)*P) (he : twiced s b=mirror s P) :
    depth s q (b+U)=psi s q := by
  have hm := translate h
  rw [he] at hm
  apply mul_left_cancel₀ (pow_ne_zero 4 hs)
  have hq' : invariant s P=(s+1)^2*q := by unfold invariant;rw [hu,hq];ring
  have hw : shift s P b=(s+1)*(b+U) := by unfold shift;rw [hu];ring
  unfold mirror test quadratic at hm
  rw [hq',hw] at hm
  unfold depth psi
  linear_combination -hm

theorem shifted_pair (hb : b≠c) (hh : theta s (b+c)=0)
    (ha : four s q b=0) (hp : depth s q b=psi s q)
    (hn : depth s q c=psi s q) (hs : s≠0) :
    (s+1)*(b*c)=(s+1)*(s+(b+c)^2)+(b+c)*q ∧
    (b*c)^2+((b+c)^2+s)*(b*c)+q*(q+s+1)=0 ∧
    s*(b*c)*((b*c)+(b+c)^2+(s+1)*(b+c)+s+q)=psi s q := by
  have h : b^2*(b^2+(s+1)*b+s+q)=c^2*(c^2+(s+1)*c+s+q) := by
    apply mul_left_cancel₀ hs
    unfold depth at hp hn
    linear_combination hp-hn
  have hd : (s+1)*(b*c)=(s+1)*(s+(b+c)^2)+(b+c)*q := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hb)
    unfold theta at hh
    grind
  refine ⟨hd,?_,?_⟩
  · unfold theta at hh
    unfold four at ha
    grind
  unfold depth at hp
  grind

theorem product_equation (h₁ : (s+1)*T=(s+1)*(s+r^2)+r*q)
    (h₂ : T^2+(r^2+s)*T+q*(q+s+1)=0) (h₃ : theta s r=0)
    (hq : q≠0) : q*(r+s+1)^2=(s+1)^2 := by
  have h : r*T=(s+1)*(q+s+1) := by
    apply mul_left_cancel₀ hq
    grind
  unfold theta at h₃
  grind

def numerator (s r : κ) := (r^2+s)*(r+s+1)^2+(s+1)*r
def obstruction (s r : κ) :=
  s*numerator s r*(numerator s r+(r^2+(s+1)*r+s)*(r+s+1)^2+(s+1)^2) +
    (s^6+s^12)*(r+s+1)^4+(s+1)^8+s^2*(s+1)^4*(r+s+1)^2

theorem product_obstruction (hs : s+1≠0)
    (h₁ : (s+1)*T=(s+1)*(s+r^2)+r*q)
    (h₂ : s*T*(T+r^2+(s+1)*r+s+q)=psi s q)
    (h₃ : q*(r+s+1)^2=(s+1)^2) :
    obstruction s r=0 := by
  have ht : T*(r+s+1)^2=numerator s r := by
    apply mul_left_cancel₀ hs
    unfold numerator
    grind
  unfold psi at h₂
  let A := (r+s+1)^2
  have he : s*T*(T+r^2+(s+1)*r+s+q)*A^2 +
      (s^6+s^12)*A^2+(s+1)^4*(q*A)^2+s^2*(s+1)^2*(q*A)*A=0 := by
    rw [h₂]
    grind
  calc
    _ = s*(T*A)*(T*A+(r^2+(s+1)*r+s)*A+q*A)+(s^6+s^12)*A^2+
        (s+1)^4*(q*A)^2+s^2*(s+1)^2*(q*A)*A := by
      unfold obstruction A
      rw [ht,h₃]
      ring
    _ = 0 := by linear_combination he

end Witt

end Cotangent
