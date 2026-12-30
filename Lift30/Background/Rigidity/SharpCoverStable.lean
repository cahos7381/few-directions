module

public import Lift30.Background.Rigidity.SharpCoverResidues

/-!
# The remaining residue two case forces doubling invariance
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
def roomAt (A : Finset G) (z : G) :=
  (mixed A z)^2+2*A.card+(if z∈A then A.card-3 else 0)

theorem Hollow.either_bound (f : Hollow A) (hi : SqInj A) (hc : CubeInj A)
    (hn : A.card%3=2) (hz : z∈restricted A) :
    roomAt A z=(A.card+2)*mixed A z ∨
      roomAt A z+A.card<(A.card+2)*mixed A z := by
  have ha : 8≤A.card := by have := f.depth;have := f.size;omega
  unfold roomAt
  by_cases hb : z∈A
  · left
    rw [ite_eq_left hb,f.vertex hi hc hb]
    omega
  rw [ite_eq_right hb,add_zero]
  have hh := f.mod hc hz
  rw [ite_eq_right hb,hn] at hh
  have hm := mixed_le A z
  rcases show mixed A z=2 ∨ mixed A z=A.card ∨
      (5≤mixed A z ∧ mixed A z+3≤A.card) by omega with h|h|⟨h,h'⟩
  · left;rw [h];ring
  · left;rw [h];ring
  right
  nlinarith [Nat.mul_le_mul_left (mixed A z-5) h',Nat.sub_add_cancel h,
    congrArg (·*mixed A z) (Nat.sub_add_cancel h),congrArg (·*A.card) (Nat.sub_add_cancel h)]

theorem Hollow.stable (f : Hollow A) (hi : SqInj A) (hc : CubeInj A)
    (hn : A.card%3=2) : mixed A 1=A.card := by
  have ht : (∑ z∈restricted A, roomAt A z)+A.card=
      (∑ z∈restricted A, (A.card+2)*mixed A z)+mixed A 1 := by
    unfold roomAt
    rw [sum_add_distrib,sum_add_distrib,sum_const,sum_ite_mem,
      inter_eq_right.mpr f.sub,sum_const,smul_eq_mul,smul_eq_mul,f.moment hi,←mul_sum,f.total]
    have hv := budget A
    have hh := f.size
    have hl := Nat.sub_add_cancel (show 3≤A.card by have := f.large;omega)
    nlinarith [congrArg (·*A.card) hv,congrArg (·*A.card) hh,congrArg (·*A.card) hl]
  have he (z) (hz : z∈restricted A) : roomAt A z=(A.card+2)*mixed A z := by
    rcases f.either_bound hi hc hn hz with h|h
    · exact h
    have hw := sum_le_sum (s:=(restricted A).erase z) (f:=roomAt A)
      (g:=fun w => (A.card+2)*mixed A w)
      (fun w hw => by
        rcases f.either_bound hi hc hn (mem_erase.mp hw).2 with hh|hh <;> omega)
    rw [←sum_erase_add _ _ hz,←sum_erase_add _ (fun w => (A.card+2)*mixed A w) hz] at ht
    omega
  rw [sum_congr rfl he] at ht
  omega

theorem Hollow.doubling (f : Hollow A) (hi : SqInj A) (hc : CubeInj A)
    (hn : A.card%3=2) (hx : x∈A) : x*x∈A := by
  have h := f.stable hi hc hn
  rw [f.central] at h
  exact (mem_filter.mp ((eq_of_subset_of_card_le (filter_subset ..) h.ge).symm.subset hx)).2

theorem Hollow.fifth (f : Hollow A) (hi : SqInj A) (hc : CubeInj A)
    (hn : A.card%3=2) (hx : x∈A) : x^5=1 := by
  have hu : x≠1 := fun he => f.missing (he ▸ hx)
  have hv : x^3≠1 := fun he => f.missing (he ▸ f.cube hx)
  have h₂ := f.doubling hi hc hn hx
  have h₄ := f.doubling hi hc hn h₂
  have he : x*x*(x*x)=x⁻¹ := by
    by_contra he
    have ha : x*x≠x := fun h => hu (mul_right_cancel (h.trans (one_mul _).symm))
    have hb : x*x*(x*x)≠x*x :=
      fun h => f.nonfixed hx (mul_right_cancel (h.trans (one_mul _).symm))
    have hd : x*x*(x*x)≠x := by
      rw [←mul_assoc,←sq,←pow_succ]
      exact fun h => hv (mul_right_cancel (h.trans (one_mul _).symm))
    apply hv
    rw [pow_succ,sq]
    exact f.axis₁.cross h₂ hx h₄ (f.inv hx) ha he hb hd
      (by rw [mul_assoc (x*x) (x*x),mul_inv_cancel_right])
  rw [show (5:ℕ)=2+2+1 by decide,pow_succ,pow_add,sq,he,inv_mul_cancel]

end Pressure.Cover

end Directions
