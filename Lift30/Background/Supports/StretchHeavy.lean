module

public import Lift30.Background.Supports.StretchSupport

/-!
# A penalty for each ordinary quotient with three or more representations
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
variable {c d p q u' v' : G}
def heavy (A : Finset G) := (A/A).filter fun z => z*z≠1 ∧ 3≤r A z
def bare (A : Finset G) := A.filter fun x => x*x∉restricted A

theorem bare_size (A : Finset G) : (bare A).card+marked A=A.card := by
  have he : marked A=(A.filter fun x => x*x∈restricted A).card := by
    symm
    rw [card_eq_sum_card_fiberwise (s:=A.filter fun x => x*x∈restricted A) (f:=fun x => x*x)
      (t:=restricted A) (fun _ hx => (mem_filter.mp hx).2)]
    refine sum_congr rfl fun z hz => ?_
    rw [filter_filter]
    apply congrArg Finset.card
    exact filter_congr (fun x _ => and_iff_right_of_imp (by rintro rfl;exact hz))
  rw [he,bare,add_comm,card_filter_add_card_filter_not]

theorem heavy_charge (hz : z∈A/A) :
    3*r A z+(if z∈torsion A then r A z else 0)+(if z=1 then A.card^2+4 else 0)+
      (if z∈heavy A then 2 else 0) ≤
    (r A z)^2+2+(if z∈torsion A then 2 else 0)+(if z=1 then 4*A.card else 0) := by
  by_cases hh : z∈heavy A
  · obtain ⟨-,hn,hr⟩ := mem_filter.mp hh
    have ht : z∉torsion A := fun h => hn (mem_filter.mp h).2
    have he : z≠1 := by rintro rfl;exact hn (one_mul _)
    simp only [ite_eq_left hh,ite_eq_right ht,ite_eq_right he]
    nlinarith
  rw [ite_eq_right hh,add_zero]
  exact charge hz

theorem heavy_lower (hA : A.Nonempty) :
    4*A.card^2+4+(∑ z∈A*A, (diag A z)^2)+2*(heavy A).card ≤
    energy A+2*(A/A).card+2*(torsion A).card+4*A.card := by
  obtain ⟨x,hx⟩ := hA
  have h₁ : (1:G)∈A/A := by simpa using div_mem_div hx hx
  have h₂ : torsion A⊆A/A := filter_subset ..
  have h₃ : heavy A⊆A/A := filter_subset ..
  have h := sum_le_sum (s:=A/A) (fun _ hz => heavy_charge hz)
  simp only [sum_add_distrib,←mul_sum,sum_r,sum_ite_mem,inter_eq_right.mpr h₂,
    inter_eq_right.mpr h₃,sum_ite_eq',h₁,ite_true,sum_const,smul_eq_mul] at h
  rw [diagonal_moment]
  unfold energy
  omega

theorem refined (hA : A.Nonempty) (hk : (torsion A).card≤k) (hn : (A/A).card≤N) :
    A.card^2+2+(heavy A).card+2*(bare A).card ≤
      N+k+3*A.card+2*lost A*(lost A+k+1) := by
  have hl := heavy_lower hA
  have hu := upper (fun z => (diag_le A z).trans hk)
  have hs := spread_total A
  have hm := bare_size A
  nlinarith

end Pressure

end Directions
