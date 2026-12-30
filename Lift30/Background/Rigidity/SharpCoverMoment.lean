module

public import Lift30.Background.Rigidity.SharpCoverMixed

/-!
# The second moment measures intersection with the doubles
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

theorem Hollow.central :
    mixed A 1=(A.filter fun x => x*x∈A).card := by
  unfold mixed
  congr 1
  refine filter_congr fun x _ => ?_
  rw [one_div]
  exact ⟨fun h => by simpa using bnd.inv h,fun h => bnd.inv h⟩

theorem Hollow.subtotal :
    (∑ z∈A, s A z)=2*A.card+mixed A 1 := by
  have hs : (∑ z∈A, diag A z)=mixed A 1 := by
    rw [bnd.central,card_eq_sum_card_fiberwise
      (s:=A.filter fun x => x*x∈A) (t:=A) (f:=fun x => x*x) (fun _ hx => (mem_filter.mp hx).2)]
    refine sum_congr rfl fun z hz => ?_
    rw [filter_filter,diag]
    apply congrArg Finset.card
    exact filter_congr (fun x _ => (and_iff_right_of_imp (by rintro rfl;exact hz)).symm)
  have hv (z) (hz : z∈A) : s A z=diag A z+2 :=
    bnd.off (bnd.sub hz) (fun he => bnd.missing (he ▸ hz))
  rw [sum_congr rfl hv,sum_add_distrib,hs,sum_const,smul_eq_mul]
  omega

theorem Hollow.diagonal (hi : SqInj A) (hz : z∈restricted A) :
    diag A (z*z)=(if z∈A then 1 else 0) := by
  have he : (A.filter fun x => x*x=z*z)=A.filter fun x => x=z := by
    refine filter_congr fun x hx => ?_
    exact ⟨fun h => hi (bnd.sub hx) hz h,by rintro rfl;rfl⟩
  rw [diag,he,filter_eq']
  split <;> simp

theorem Hollow.r_square (hi : SqInj A) (hx : x∈A) (hy : y∈A) :
    r A ((x*x)/(y*y))=2+(if x/y∈A then 1 else 0)+(if y=x then 2*lost A else 0) := by
  have hz := bnd.group.div_mem (bnd.sub hx) (bnd.sub hy)
  rw [←div_mul_div_comm,bnd.r_eq_s,density,bnd.diagonal hi hz,
    ite_eq_left (bnd.group.mul_mem hz hz),add_comm _ 2]
  by_cases he : y=x
  · rw [he,div_self',one_mul,bnd.axis₁.central,ite_eq_left rfl]
  have ht : x/y*(x/y)≠1 := by
    intro hh
    have hh' : x/y=(1:G) := hi hz bnd.group.one_mem (hh.trans (one_mul _).symm)
    exact he (div_eq_one.mp hh').symm
  rw [ite_eq_right he,Nat.eq_zero_of_not_pos (fun h => ht (bnd.axis₁.only h))]

theorem Hollow.moment (hi : SqInj A) :
    (∑ z∈restricted A, (mixed A z)^2)=3*A.card^2+mixed A 1 := by
  have h (x) (hx : x∈A) : translate (x*x) A⊆restricted A :=
    image_subset_iff.mpr (fun _ hy => bnd.group.mul_mem
      (bnd.group.mul_mem (bnd.sub hx) (bnd.sub hx)) (bnd.sub hy))
  have hs (x) (hx : x∈A) :
      (∑ y∈A, (translate (x*x) A∩translate (y*y) A).card)=
        A.card*2+s A x+2*lost A := by
    have hv : (∑ y∈A, if x/y∈A then 1 else 0)=s A x := by
      rw [←card_filter]
      unfold s
      simp only [mem_translate_inv,div_eq_mul_inv,mul_comm x]
    simp_rw [r_inter]
    rw [sum_congr rfl (fun y hy => bnd.r_square hi hx hy),sum_add_distrib,sum_add_distrib,
      hv,sum_const,smul_eq_mul,sum_ite_eq',ite_eq_left hx]
  conv_lhs => simp only [mixed_as]
  rw [count_pairs _ _ _ h,sum_congr rfl hs,sum_add_distrib,sum_add_distrib,sum_const,
    sum_const,smul_eq_mul,smul_eq_mul]
  have hv := bnd.subtotal
  nlinarith [congrArg (·*A.card) bnd.size]


omit bnd in
theorem mixed_le (A : Finset G) (z : G) : mixed A z≤A.card := card_filter_le ..

end Pressure.Cover

end Directions
