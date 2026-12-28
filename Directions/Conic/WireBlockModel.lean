module

public import Directions.Conic.WireSpare

/-!
# Sharpness for a single long block of the smallest directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

variable {R T L H W D B₁ : ℕ} {I : Finset ℕ} {a₀ a₁ : ℕ × ℂ}
namespace Local

open LinearBound
variable {h : ℕ} {F : PlaneMap}

def first (n D : ℕ) := n-(2*(D-1)+horizon 1)

theorem model (hd : 2≤D) (hn : 10^15*D≤n) :
    ∃ P A, Case P A n (D-1) (n-2*(D-1)+n%2) ∧
    (lines P).card+D^2 = D*n+1+D*(n%2) ∧ (lines P).card≤D*n ∧
    99*n≤100*first n D ∧ Blocks P (range (first n D)) 1 := by
  obtain ⟨P,A,c⟩ := build (n:=n) (k:=D-1) (by omega)
  let h := n-2*(D-1)+n%2
  have hh : h+2*(D-1)=n+n%2 := by unfold h;omega
  have ht : (lines P).card+D^2=D*n+1+D*(n%2) := by
    have he : D-1+1=D := by omega
    rw [c.dirs,he]
    change D*h+(D-1)^2+D^2=_
    have hz := Nat.mul_le_mul_left D (le_of_eq hh)
    have hu := Nat.mul_le_mul_left D (ge_of_eq hh)
    nlinarith [congrArg (fun x => x^2) he,congrArg (fun x => D*x) he]
  have he : D+1≤D^2 := by nlinarith
  have hi : 99*n≤100*first n D := by unfold first horizon margin;omega
  refine ⟨P,A,c,ht,?_,hi,?_⟩
  · have := Nat.mul_le_mul_left D (show n%2≤1 by omega)
    rw [mul_one] at this;omega
  intro i hi'
  have hc := c.gap
  have hu := c.most (by omega) (l:=first n D) (i:=i) (by unfold first horizon margin;omega)
  apply (Nat.mul_le_mul_left _ hu).trans
  rw [card_range,c.size,show D-1+1=D by omega,←mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

end Local

end Wiring

end Directions
