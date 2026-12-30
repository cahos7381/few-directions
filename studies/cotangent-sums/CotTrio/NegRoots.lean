/-
Few Directions Project. Apache-2.0.
-/
module

public import CotTrio.Shift

/-!
# Eliminating the distance between two negative endpoints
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

def coef₂ (s : κ) := s^11 + s^9 + s^7 + s^4 + s^3 + s^2 +
  s
def coef₁ (s : κ) := s^12 + s^11 + s^10 + s^9 + s^8 + s^7 +
  s^4 + s^3 + s^2 + s
def coef₀ (s : κ) := s^14 + s^12 + s^8 + s^4 + s^2 + 1

theorem reduced_quadratic (hs : s+1≠0) (hr : theta s r=0)
    (ho : obstruction s r=0) :
    coef₂ s*r^2+coef₁ s*r+coef₀ s=0 := by
  apply (mul_eq_zero.mp (show (s+1)^2*_=0 from ?_)).resolve_left (pow_ne_zero _ hs)
  unfold theta at hr
  unfold obstruction numerator at ho
  unfold coef₂ coef₁ coef₀
  grind

def det3 (a b c d e f g h i : κ) :=
  a*(e*i+f*h)+b*(d*i+f*g)+c*(d*h+e*g)

theorem determinant_zero {g h i : κ} (u : a+b*r+c*r^2=0)
    (v : d+e*r+f*r^2=0) (w : g+h*r+i*r^2=0) :
    det3 a b c d e f g h i = 0 := by
  unfold det3
  grind

def normQuad (s d e f : κ) :=
  det3 f e d (d*s*(s+1)) (f+d*s) e (e*s*(s+1)) (d*s*(s+1)+e*s) (f+d*s)

theorem norm_zero (hr : theta s r=0) (h : d*r^2+e*r+f=0) :
    normQuad s d e f = 0 := by
  unfold theta at hr
  unfold normQuad
  apply determinant_zero (r:=r) <;> grind

def pent (s : κ) := s^4+s^3+s^2+s+1
def septic (s : κ) := s^7+s^4+1

theorem negative_shape (hs : s+1≠0) (hr : theta s r=0) (ho : obstruction s r=0) :
    pent s=0 ∨ septic s=0 := by
  have h : (s+1)^4*(pent s)^6*(septic s)^2=0 := by
    rw [←norm_zero hr (reduced_quadratic hs hr ho)]
    unfold normQuad det3 coef₂ coef₁ coef₀ pent septic
    grind
  rw [mul_eq_zero,mul_eq_zero] at h
  exact (h.imp_left (fun h => eq_zero_of_pow_eq_zero (h.resolve_left (pow_ne_zero _ hs)))).imp_right
    eq_zero_of_pow_eq_zero

theorem negative_distance (hs : s+1≠0) (hr : theta s r=0) (ho : obstruction s r=0) :
    (pent s=0 ∧ r=s^2+s+1) ∨ (pent s=0 ∧ r=s^3+s^2) ∨
      (septic s=0 ∧ r=s^5) := by
  have h := reduced_quadratic hs hr ho
  rcases negative_shape hs hr ho with hx|hx
  · have hk : (r-(s^2+s+1))*(r-(s^3+s^2))=0 := by
      clear ho hr hs
      unfold pent at hx
      unfold coef₂ coef₁ coef₀ at h
      grind
    exact (mul_eq_zero.mp hk).imp (fun h => ⟨hx,sub_eq_zero.mp h⟩)
      (fun h => Or.inl ⟨hx,sub_eq_zero.mp h⟩)
  refine Or.inr (Or.inr ⟨hx,?_⟩)
  clear ho hs
  unfold septic at hx
  unfold coef₂ coef₁ coef₀ at h
  unfold theta at hr
  grind

end Witt

end Cotangent

