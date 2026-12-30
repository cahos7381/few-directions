module

public import Lift30.Background.Rigidity.SharpCoverCube

/-!
# Triple congruences and the contribution of the vertices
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
variable (bnd : Hollow A)
include bnd

theorem Hollow.eqn (hz : z∈restricted A) :
    (triples A z).card=2*A.card+mixed A z+(if z∈A then 2*lost A else 0) := by
  have he (x) (hx : x∈A) :
      s A (z/x)=2+diag A (z/x)+(if x=z then 2*lost A else 0) := by
    have hu := bnd.group.div_mem hz (bnd.sub hx)
    by_cases hh : x=z
    · rw [hh,div_self',density,ite_eq_left bnd.group.one_mem,bnd.axis₁.central,ite_eq_left rfl,
        add_comm 2]
    rw [bnd.off hu (div_ne_one_of_ne (Ne.symm hh)),ite_eq_right hh,add_zero,add_comm]
  rw [uniform,sum_congr rfl he,sum_add_distrib,sum_add_distrib,mixed_sum,sum_ite_eq',
    sum_const,smul_eq_mul,mul_comm A.card]

theorem Hollow.total : (∑ z∈restricted A, mixed A z)=A.card^2 := by
  have h (x) (hx : x∈A) : translate (x*x) A⊆restricted A :=
    image_subset_iff.mpr (fun _ hy => bnd.group.mul_mem
      (bnd.group.mul_mem (bnd.sub hx) (bnd.sub hx)) (bnd.sub hy))
  simp_rw [mixed_as]
  rw [←count_both _ _ _ h]
  simp [sq]

theorem Hollow.mod (hi : CubeInj A) (hz : z∈restricted A) :
    mixed A z%3=(if z∈A then 0 else A.card%3) := by
  have h := triple_mod A z
  rw [bnd.eqn hz,bnd.hits hi] at h
  unfold Nat.ModEq at h
  have hn := bnd.size
  split_ifs at h ⊢ <;> omega

theorem Hollow.vertex_sum (hi : SqInj A) : (∑ z∈A, mixed A z)=3*A.card := by
  have hk (x) (hx : x∈A) : (A∩translate (x*x) A).card=3 := by
    have hd : diag A (x*x)=1 := by
      rw [diag,card_eq_one]
      refine ⟨x,?_⟩
      ext y
      rw [mem_filter,mem_singleton]
      exact ⟨fun h => hi (bnd.sub h.1) (bnd.sub hx) h.2, by rintro rfl;exact ⟨hx,rfl⟩⟩
    change r A (x*x)=3
    rw [bnd.r_eq_s,bnd.off (bnd.group.mul_mem (bnd.sub hx) (bnd.sub hx)) (bnd.nonfixed hx),hd]
  let T := fun x => A∩translate (x*x) A
  have ht := count_both A A T (fun _ _ => inter_subset_left)
  rw [sum_congr rfl (show ∀ x∈A, (T x).card=3 from hk),sum_const,smul_eq_mul,mul_comm] at ht
  refine Eq.trans ?_ ht.symm
  refine sum_congr rfl fun z hz => ?_
  simp only [mixed_as,T,mem_inter,hz,true_and]

theorem Hollow.vertex (hi : SqInj A) (hc : CubeInj A) (hz : z∈A) : mixed A z=3 := by
  have hv (x) (hx : x∈A) : 3≤mixed A x := by
    have hm := bnd.mod hc (bnd.sub hx)
    rw [ite_eq_left hx] at hm
    have hn : 0<mixed A x := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by
      rw [div_mul_eq_div_div,div_self',one_div];exact bnd.inv hx⟩⟩
    omega
  have hs : (∑ x∈A, (3:ℕ))=∑ x∈A, mixed A x := by
    rw [sum_const,smul_eq_mul,mul_comm,bnd.vertex_sum hi]
  exact ((sum_eq_sum_iff_of_le hv).mp hs z hz).symm

end Pressure.Cover

end Directions
