module

public import Lift30.Background.Results.JamisonFullCover

/-!
# A second supporting line for the quotient energy
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure.Cover

open scoped Classical Pointwise
open Energy Incidence CompleteViews.Rates
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q : G} {l i j : ℕ}
variable {H X Y U V : Finset G}
theorem lower23 (hv : A.Nonempty) :
    6*A.card^2+6≤energy A+6*(A/A).card+5*A.card := by
  obtain ⟨x,hx⟩ := hv
  have h1 : (1:G)∈A/A := by simpa using div_mem_div hx hx
  have hl (z : G) : 5*r A z+(if z=1 then A.card^2+6 else 0) ≤
      (r A z)^2+6+(if z=1 then 5*A.card else 0) := by
    by_cases hz : z=1
    · simp [hz,r,translate_one,add_comm]
    simp only [ite_eq_right hz,add_zero]
    rcases le_or_gt (r A z) 2 with h|h
    · interval_cases r A z <;> decide
    nlinarith
  have h := sum_le_sum (s:=A/A) (fun z _ => hl z)
  simp only [sum_add_distrib,←mul_sum,sum_r,sum_ite_eq',h1,ite_true,sum_const,smul_eq_mul] at h
  unfold energy
  omega

theorem diag_square_le (h : (torsion A).card≤k) :
    (∑ z∈A*A, (diag A z)^2) ≤ k*A.card := by
  rw [←diag_sum A, mul_sum]
  exact sum_le_sum fun z _ => by rw [sq];exact Nat.mul_le_mul_right _ ((diag_le _ _).trans h)

theorem constraint23 (f : Full A k) :
    4*A.card^2+6 ≤ 6*(restricted A).card+(7+k)*A.card+4*(1+k)*lost A+spread A := by
  have h := lower23 f.ne
  have h₁ := upper (fun z => (diag_le A z).trans f.quota)
  have h₂ := diag_square_le f.quota
  have h₃ := f.quot
  have h₄ := marked_le A
  nlinarith

structure Edge (A : Finset G) : Prop extends Full A 1 where
  depth : 3≤lost A
  size : A.card=2*lost A+2

theorem Edge.tight (f : Edge A) :
    4*lost A^2≤spread A+4*lost A := by
  have h := constraint23 f.toFull
  have hx := budget A
  have hh := f.size
  nlinarith [congrArg (·^2) hh]

end Pressure.Cover

end Directions
