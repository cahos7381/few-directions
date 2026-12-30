module

public import Lift30.Background.Groups.WeightPopular

/-!
# Equality forces every projective product and quotient estimate to be tight
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure

open scoped Classical Pointwise
open Energy Incidence
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}

def EqLower (A : Finset G) :=
  4*A.card^2+4+(∑ z∈A*A, (diag A z)^2)=
    energy A+2*(A/A).card+2*(torsion A).card+4*A.card

def EqUpper (A : Finset G) (k : ℕ) :=
  energy A+2*A.card=(∑ z∈A*A, (diag A z)^2)+2*A.card^2+
      2*(1+k)*(2*lost A)+spread A+4*marked A

def Sharp (A : Finset G) (k N : ℕ) :=
  A.card^2+2=N+k+3*A.card+2*lost A*(lost A+k+1)

theorem sharp_iff (hA : A.Nonempty) (hk : (torsion A).card≤k) (hd : (A/A).card≤N) :
    Sharp A k N ↔ (A/A).card=N ∧ (torsion A).card=k ∧ marked A=A.card ∧
      spread A=4*(lost A)^2 ∧ EqLower A ∧ EqUpper A k := by
  have h₁ := lower hA
  have h₂ := upper (fun z => (diag_le A z).trans hk)
  have h₃ := spread_total A
  have h₄ := marked_le A
  unfold Sharp EqLower EqUpper
  rw [show 2*lost A*(lost A+k+1)=2*(lost A)^2+2*((1+k)*lost A) by ring]
  rw [show 2*(1+k)*(2*lost A)=4*((1+k)*lost A) by ring] at h₂ ⊢
  omega

end Pressure

end Directions
