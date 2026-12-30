module

public import Lift30.Background.Groups.WeightLower

/-!
# Bounding the product moment by the distribution of repeated directions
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

def spread (A : Finset G) := ∑ z∈A*A, (excess A z)^2

theorem price (hk : diag A z≤k) :
    (s A z)^2+2*diag A z ≤ (diag A z)^2+2*s A z+2*(1+k)*excess A z+
      (excess A z)^2+4*(if z∈restricted A then diag A z else 0) := by
  by_cases hz : z∈restricted A
  · rw [density,ite_eq_left hz,ite_eq_left hz]
    nlinarith [Nat.mul_le_mul_right (excess A z) hk]
  rw [density,ite_eq_right hz,ite_eq_right hz,excess,empty hz,card_empty]
  simp

theorem upper (hk : ∀ z, diag A z≤k) :
    energy A+2*A.card ≤ (∑ z∈A*A, (diag A z)^2)+2*A.card^2+
      2*(1+k)*(2*lost A)+spread A+4*marked A := by
  have h := sum_le_sum (s:=A*A) (fun z _ => price (hk z))
  simp only [sum_add_distrib,←mul_sum,diag_sum,sum_s,excess_sum,
    sum_ite_mem,inter_eq_right.mpr (restricted_subset A)] at h
  rw [energy_eq]
  exact h

theorem weight (hA : A.Nonempty) (hk : ∀ z, diag A z≤k) :
    2*A.card^2+4 ≤ 2*(A/A).card+2*(torsion A).card+2*A.card+4*marked A+
      4*(1+k)*lost A+spread A := by
  have h := upper hk
  have h' := lower hA
  rw [show 2*(1+k)*(2*lost A)=4*(1+k)*lost A by ring] at h
  omega

theorem spread_le (h : ∀ z, excess A z≤u) : spread A≤u*(2*lost A) := by
  rw [←excess_sum, mul_sum]
  exact sum_le_sum fun z _ => by rw [sq];exact Nat.mul_le_mul_right _ (h z)

theorem spread_total (A : Finset G) : spread A≤4*(lost A)^2 := by
  simpa only [show 2*lost A*(2*lost A)=4*(lost A)^2 by ring] using spread_le (excess_le A)

end Pressure

end Directions
