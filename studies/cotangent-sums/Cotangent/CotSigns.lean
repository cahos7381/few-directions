/-
Few Directions Project. Apache-2.0.
-/
module

public import Cotangent.CotSecond

/-!
# Comparing the second residues of the two diagonals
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

def invariant (s P : κ) := P*(P+s+1)
def diag (s P : κ) :=
  s^8+s^7+s^6+(s^5+s^3)*P+(s^2+1)*P^2+(s+1)*P^3
def test (s P : κ) := (invariant s P)^2+s^2*invariant s P+s^6+s^12
def mirror (s P : κ) := diag s P+(s+1)^4*test s P
def reset (s P : κ) := P+s^2*(s+1)

theorem diagonal_second_pos (hx : Red ρ x a₀) (hy : Red ρ y b₀)
    (hu : positive σ x) (hv : positive σ y) :
    Red ρ (delta σ (delta σ (x+y))) (diag (a₀+b₀) (a₀*b₀)) := by
  have h := ((hu.second hx).add (hv.second hy)).next.change
  convert h using 1
  unfold diag
  grind

theorem diagonal_second_neg (hx : Red ρ x a₀) (hy : Red ρ y b₀)
    (hu : negative σ x) (hv : negative σ y) :
    Red ρ (delta σ (delta σ (x+y))) (mirror (a₀+b₀) (reset (a₀+b₀) (a₀*b₀))) := by
  have h := ((hu.second hx).add (hv.second hy)).next.change
  convert h using 1
  unfold mirror test invariant reset diag
  grind

omit [CharP κ 2] in
theorem signs_test (hs : s₀+1≠0) (he : diag s₀ t₀=mirror s₀ t₀) :
    test s₀ t₀=0 := by
  apply (mul_eq_zero.mp (show (s₀+1)^4*test s₀ t₀=0 from ?_)).resolve_left (pow_ne_zero _ hs)
  unfold mirror at he
  linear_combination -he

def shift (s P b : κ) := (s+1)*b+P
def quadratic (s P z : κ) := z^2+(s+1)^2*z+s*(s+1)^2+invariant s P

theorem translate (h : quartic s₀ b₀=(s₀+1)*t₀) :
    twiced s₀ b₀=diag s₀ t₀+s₀*(shift s₀ t₀ b₀)^2*quadratic s₀ t₀ (shift s₀ t₀ b₀) := by
  rw [division s₀ t₀ b₀,h,sub_self,zero_mul,zero_add]
  unfold diag shift quadratic invariant cubic base leading middle trailing
  unfold quartic at h
  grind

theorem alternative (hs : s₀≠0) (h : quartic s₀ b₀=(s₀+1)*t₀)
    (he : twiced s₀ b₀=diag s₀ t₀) :
    shift s₀ t₀ b₀=0 ∨ quadratic s₀ t₀ (shift s₀ t₀ b₀)=0 := by
  have hu : s₀*(shift s₀ t₀ b₀)^2*quadratic s₀ t₀ (shift s₀ t₀ b₀)=0 := by
    linear_combination he - translate h
  rw [mul_eq_zero,mul_eq_zero,sq_eq_zero_iff] at hu
  exact hu.imp_left (fun h => h.resolve_left hs)

end Witt

end Cotangent
