module

public import Directions.NearMinimum.ExtraRowsStack

/-!
# Rounding the price of the exceptional columns
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

def precision (d g l : ℕ) := d*(4*g*l+g*g)+1

def allowance (d D g l : ℕ) := d*(6*l+8*l^2)+2*d*l*g+12*d*g^2*D

theorem price_nat {j x : ℕ} (ht : t ≤ g) (hr : k*n ≤ d*r)
    (hx : n ≤ x+g) (hj : r ≤ j+g*(6*D))
    (hs : allowance d D g l < n)
    (hu : 2*(l*x+t*j) ≤ 2*(D*n)+6*l+8*l^2+
      (4*t*l+t*t)*(n/precision d g l)) :
    d*l+k*t ≤ d*D := by
  have h₀ : d*(4*t*l+t*t) ≤ precision d g l :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_right l (Nat.mul_le_mul_left 4 ht)) (Nat.mul_le_mul ht ht))).trans
      (Nat.le_succ _)
  have h₁ := (Nat.mul_le_mul_right (n/precision d g l) h₀).trans
    (Nat.mul_div_le n (precision d g l))
  by_contra! h
  have h₂ := Nat.mul_le_mul_right n (show d*D+1 ≤ d*l+k*t from h)
  unfold allowance at hs
  linarith only [h₁,h₂,hs,Nat.mul_le_mul_left d hu,Nat.mul_le_mul_left t hr,
    Nat.mul_le_mul_left (d*t) hj,Nat.mul_le_mul_left (d*l) hx,Nat.mul_le_mul_right (d*g*D) ht]

end CompleteViews

end Directions
