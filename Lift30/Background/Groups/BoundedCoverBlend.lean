module

public import Lift30.Background.Groups.BoundedCoverTriples

/-!
# The mixed convolution of the vertex set and its doubles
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
def mixed (A : Finset G) (z : G) := (A.filter fun x => z/(x*x)∈A).card

theorem uniform (A : Finset G) (z : G) :
    (triples A z).card=∑ x∈A, s A (z/x) := by
  rw [card_eq_sum_card_fiberwise (s:=triples A z) (t:=A) (f:=Prod.fst)
    (fun p hp => (triple_mem.mp hp).1)]
  refine sum_congr rfl fun a ha => ?_
  unfold s
  refine card_bij' (fun p _ => p.2.1) (fun y _ => (a,y,y⁻¹*(z/a))) ?_ ?_ ?_ ?_
  · rintro ⟨x,y,w⟩ h
    obtain ⟨hp,hx⟩ := mem_filter.mp h
    change x=a at hx
    subst x
    obtain ⟨-,hy,hw,rfl⟩ := triple_mem.mp hp
    exact mem_filter.mpr ⟨hy,by rw [mul_div_cancel_left];exact mem_translate hw⟩
  · intro y hy
    obtain ⟨hy,hh⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨triple_mem.mpr ⟨ha,hy,mem_translate_inv.mp hh,
      by rw [mul_inv_cancel_left,mul_div_cancel]⟩,rfl⟩
  · rintro ⟨x,y,w⟩ h
    obtain ⟨hp,hx⟩ := mem_filter.mp h
    change x=a at hx
    subst x
    obtain ⟨-,-,-,rfl⟩ := triple_mem.mp hp
    simp
  intro y _
  rfl

theorem mixed_sum (A : Finset G) (z : G) : (∑ x∈A, diag A (z/x))=mixed A z := by
  let B := fun x => A.filter fun y => y*y=z/x
  refine (count_both A A B (fun _ _ => filter_subset ..)).trans ?_
  rw [mixed,card_filter]
  refine sum_congr rfl fun y hy => ?_
  have he : (A.filter fun x => y∈B x)=A.filter fun x => x=z/(y*y) := by
    apply filter_congr
    intro x _
    rw [show B x=A.filter (fun y => y*y=z/x) by rfl,mem_filter,and_iff_right hy,
      eq_comm,div_eq_iff_eq_mul,eq_comm (a:=x),div_eq_iff_eq_mul,mul_comm (y*y)]
  rw [he,filter_eq']
  split <;> simp

theorem Centered.eqn (bnd : Centered A k) (hz : z∈restricted A) :
    (triples A z).card=2*A.card+mixed A z+(if z∈A then 2*lost A else 0) := by
  have he (x) (hx : x∈A) :
      s A (z/x)=2+diag A (z/x)+(if x=z then 2*lost A else 0) := by
    have hu := bnd.group.div_mem hz (bnd.sub hx)
    by_cases hh : x=z
    · rw [hh,div_self',density,ite_eq_left bnd.group.one_mem,bnd.focus.central,ite_eq_left rfl,
        add_comm 2]
    rw [bnd.off hu (div_ne_one_of_ne (Ne.symm hh)),ite_eq_right hh,add_zero,add_comm]
  rw [uniform,sum_congr rfl he,sum_add_distrib,sum_add_distrib,mixed_sum,sum_ite_eq',
    sum_const,smul_eq_mul,mul_comm A.card]

end Pressure.Cover

end Directions
