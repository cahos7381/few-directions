module

public import Lift30.Background.Groups.WeightEqual

/-!
# All nonidentity quotients occur once or twice in the equality case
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

def Small (A : Finset G) := ∀ z∈A/A, z≠1 →
  r A z=2 ∨ (z*z≠1 ∧ r A z=1)

theorem small_iff (hA : A.Nonempty) : EqLower A ↔ Small A := by
  obtain ⟨x,hx⟩ := hA
  have h₁ : (1:G)∈A/A := by simpa using div_mem_div hx hx
  have h₂ : torsion A⊆A/A := filter_subset ..
  have h := sum_eq_sum_iff_of_le (s:=A/A) (fun _ hz => charge hz)
  simp only [sum_add_distrib,←mul_sum,sum_r,sum_ite_mem,inter_eq_right.mpr h₂,
    sum_ite_eq',h₁,ite_true,sum_const,smul_eq_mul] at h
  unfold EqLower Small
  rw [diagonal_moment]
  unfold energy
  rw [show 4*A.card^2+4+(∑ z∈torsion A, r A z)=
    3*A.card^2+(∑ z∈torsion A, r A z)+(A.card^2+4) by ring,
    mul_comm 2 (A/A).card,mul_comm 2 (torsion A).card,h]
  constructor
  · intro hv z hz hn
    specialize hv z hz
    simp only [ite_eq_right hn,torsion,mem_filter,hz,true_and] at hv
    by_cases ht : z*z=1
    · rw [ite_eq_left ht,ite_eq_left ht] at hv
      exact .inl (by nlinarith)
    rw [ite_eq_right ht,ite_eq_right ht] at hv
    rcases le_or_gt (r A z) 1 with h|h
    · exact .inr ⟨ht,by nlinarith⟩
    exact .inl (by nlinarith)
  intro hv z hz
  by_cases he : z=1
  · subst z
    simp [r,torsion,h₁,translate_one]
    omega
  simp only [ite_eq_right he,torsion,mem_filter,hz,true_and]
  rcases hv z hz he with h|⟨ht,h⟩
  · rw [h]
    split <;> decide
  rw [h,ite_eq_right ht,ite_eq_right ht]
  decide

end Pressure

end Directions
