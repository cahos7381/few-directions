module

public import Lift30.Background.Groups.WeightBudget

/-!
# A quadratic lower bound that absorbs the complete diagonal moment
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

theorem charge (hz : z∈A/A) :
    3*r A z+(if z∈torsion A then r A z else 0)+(if z=1 then A.card^2+4 else 0) ≤
    (r A z)^2+2+(if z∈torsion A then 2 else 0)+(if z=1 then 4*A.card else 0) := by
  by_cases he : z=1
  · subst z
    have ht : (1:G)∈torsion A := mem_filter.mpr ⟨hz,one_mul _⟩
    simp [ht,r,translate_one]
    omega
  simp only [ite_eq_right he]
  split
  · zify
    nlinarith [sq_nonneg ((r A z:ℤ)-2)]
  rcases le_or_gt (r A z) 1 with h|h
  · interval_cases r A z <;> decide
  nlinarith

theorem lower (hA : A.Nonempty) :
    4*A.card^2+4+(∑ z∈A*A, (diag A z)^2) ≤
    energy A+2*(A/A).card+2*(torsion A).card+4*A.card := by
  obtain ⟨x,hx⟩ := hA
  have h₁ : (1:G)∈A/A := by simpa using div_mem_div hx hx
  have h₂ : torsion A⊆A/A := filter_subset ..
  have h := sum_le_sum (s:=A/A) (fun _ hz => charge hz)
  simp only [sum_add_distrib,←mul_sum,sum_r,sum_ite_mem,inter_eq_right.mpr h₂,
    sum_ite_eq',h₁,ite_true,sum_const,smul_eq_mul] at h
  rw [diagonal_moment]
  unfold energy
  omega

end Pressure

end Directions
