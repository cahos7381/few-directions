module

public import Lift30.Background.Groups.BoundedCoverEven

/-!
# An exact mixed second moment at odd order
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
variable (bnd : Centered A 1)
include bnd

theorem Centered.diagonal (hi : SqInj A) (hz : z∈restricted A) :
    diag A (z*z)=(if z∈A then 1 else 0) := by
  have he : (A.filter fun x => x*x=z*z)=A.filter fun x => x=z := by
    refine filter_congr fun x hx => ?_
    exact ⟨fun h => hi (bnd.sub hx) hz h,by rintro rfl;rfl⟩
  rw [diag,he,filter_eq']
  split <;> simp

theorem Centered.subtotal (hi : CubeInj A) :
    (∑ z∈A, s A z)+2=3*A.card := by
  have hh (z) (hz : z∈A) : s A z=2+(if z=1 then 1+2*lost A else 0) := by
    by_cases hn : z=1
    · rw [hn,density,ite_eq_left bnd.group.one_mem,bnd.focus.central,bnd.focus.full,
        ite_eq_left rfl]
      omega
    have he : diag A z=0 := by
      rw [diag,card_eq_zero]
      refine eq_empty_of_forall_notMem fun x ht => ?_
      obtain ⟨hx,rfl⟩ := mem_filter.mp ht
      exact bnd.not_square hi hx hn hz
    rw [bnd.off (bnd.sub hz) hn,ite_eq_right hn,he,zero_add]
  rw [sum_congr rfl hh,sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq',ite_eq_left bnd.one]
  have := bnd.size
  omega

theorem Centered.r_square (hi : SqInj A) (hx : x∈A) (hy : y∈A) :
    r A ((x*x)/(y*y))=2+(if x/y∈A then 1 else 0)+(if y=x then 2*lost A else 0) := by
  have hz := bnd.group.div_mem (bnd.sub hx) (bnd.sub hy)
  rw [←div_mul_div_comm,bnd.r_eq_s,density,bnd.diagonal hi hz,
    ite_eq_left (bnd.group.mul_mem hz hz),add_comm _ 2]
  by_cases he : y=x
  · rw [he,div_self',one_mul,bnd.focus.central,ite_eq_left rfl]
  have ht : x/y*(x/y)≠1 := by
    intro hh
    have hh' : x/y=(1:G) := hi hz bnd.group.one_mem (hh.trans (one_mul _).symm)
    exact he (div_eq_one.mp hh').symm
  rw [ite_eq_right he,Nat.eq_zero_of_not_pos (fun h => ht (bnd.focus.only h))]

theorem Centered.moment (hi : SqInj A) (hc : CubeInj A) :
    (∑ z∈restricted A, (mixed A z)^2)+2=3*A.card^2 := by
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
  simp_rw [mixed_as]
  rw [count_pairs _ _ _ h,sum_congr rfl hs,sum_add_distrib,sum_add_distrib,sum_const,
    sum_const,smul_eq_mul,smul_eq_mul]
  have hv := bnd.subtotal hc
  nlinarith [congrArg (·*A.card) bnd.size]

omit bnd in
theorem odd_exclusion (f : Centered A 1) (hi : SqInj A) (hc : CubeInj A)
    (hd : lost A%3=2) : False := by
  have h (z) (hz : z∈restricted A) : 5*mixed A z≤(mixed A z)^2+4 := by
    have hv := f.mod hc hd hz
    rcases show mixed A z=1 ∨ 4≤mixed A z by omega with h|h
    · rw [h];decide
    nlinarith
  have hh := sum_le_sum (s:=restricted A) (fun z hz => h z hz)
  rw [←mul_sum,f.total,sum_add_distrib,sum_const,smul_eq_mul] at hh
  have := budget A
  have := f.moment hi hc
  have := f.depth
  omega

end Pressure.Cover

end Directions
