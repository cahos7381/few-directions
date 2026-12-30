module

public import Lift30.Background.Rigidity.SharpCoverOrigin

/-!
# A fixed point free axis still forces closure under cubing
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

theorem Hollow.forced (hx : x∈A) (hy : y∈A) (hz : z∈A)
    (hne : y≠z) (he : y*z=x*x) : y=x⁻¹ ∨ z=x⁻¹ := by
  by_contra! hn
  have ht : y≠x := by rintro rfl;exact hne (mul_left_cancel he.symm)
  have hu : z≠x := by rintro rfl;exact hne (mul_right_cancel he)
  have h₁ : x≠y⁻¹ := by intro h;exact hn.1 (by rw [h,inv_inv])
  have h₂ : x*y⁻¹=z*x⁻¹ := by
    rw [←div_eq_mul_inv,←div_eq_mul_inv,div_eq_div_iff_mul_eq_mul,←he,mul_comm]
  have h₃ : z≠y⁻¹ := by
    intro hz'
    exact bnd.nonfixed hx (by rw [←he,hz',mul_inv_cancel])
  have hl := bnd.axis₁.cross hx (bnd.inv hy) hz (bnd.inv hx) h₁ hn.2 hu h₃ h₂
  exact ht (div_eq_one.mp (by rwa [div_eq_mul_inv] : x/y=1)).symm

theorem Hollow.cube (hx : x∈A) : x^3∈A := by
  obtain ⟨y,hy,z,hz,hne,he⟩ := mem_restricted.mp (bnd.group.mul_mem (bnd.sub hx) (bnd.sub hx))
  rcases bnd.forced hx hy hz hne he with rfl|rfl
  · rw [inv_mul_eq_iff_eq_mul] at he
    rwa [pow_succ',sq,←he]
  rw [mul_inv_eq_iff_eq_mul] at he
  rwa [pow_succ,sq,←he]

theorem Hollow.r_eq_s (z : G) : r A z=s A z := by
  rw [r,←filter_mem_eq_inter,s]
  congr 1
  refine filter_congr fun x hx => ?_
  rw [mem_translate_inv,mem_translate_inv]
  constructor
  · intro h
    simpa [mul_comm] using bnd.inv h
  intro h
  simpa [mul_comm] using bnd.inv h

theorem Hollow.off (hz : z∈restricted A) (hn : z≠1) :
    s A z=diag A z+2 := by
  have hh : excess A z=0 := Nat.eq_zero_of_not_pos (fun h => hn (bnd.axis₁.only h))
  rw [density,ite_eq_left hz,hh,add_zero]



theorem Hollow.perm (hi : CubeInj A) : cubes A=A := by
  apply eq_of_subset_of_card_le (image_subset_iff.mpr (fun _ hx => bnd.cube hx))
  have ha : Set.InjOn (fun x : G => x^3) (↑A) := hi.mono bnd.sub
  exact (card_image_of_injOn ha).ge

theorem Hollow.hits (hi : CubeInj A) (z : G) :
    countAt A z=if z∈A then 1 else 0 := by
  by_cases hz : z∈A
  · rw [ite_eq_left hz,countAt]
    have hc : z∈cubes A := (bnd.perm hi).symm.subset hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    apply card_eq_one.mpr
    refine ⟨x,?_⟩
    ext y
    rw [mem_filter,mem_singleton]
    exact ⟨fun h => hi (bnd.sub h.1) (bnd.sub hx) h.2,by rintro rfl;exact ⟨hx,rfl⟩⟩
  rw [ite_eq_right hz,countAt,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro x hm
  obtain ⟨hx,rfl⟩ := mem_filter.mp hm
  exact hz (bnd.cube hx)

end Pressure.Cover

end Directions
