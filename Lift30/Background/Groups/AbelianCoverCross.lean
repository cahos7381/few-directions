module

public import Lift30.Background.Groups.AbelianCoverAxes

/-!
# Size, intersection, and product of two distinct subgroups of order five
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
structure Cross (H X Y : Finset G) : Prop where
  left : IsFiniteSubgroup X
  right : IsFiniteSubgroup Y
  xl : X.card=5
  yl : Y.card=5
  xsub : X⊆H
  ysub : Y⊆H
  distinct : X≠Y
  size : H.card=25
  group : IsFiniteSubgroup H

def axes (X Y : Finset G) := (X∪Y).erase 1

variable (f : Cross H X Y)
include f

theorem Cross.intersection : X∩Y={(1:G)} := by
  have hv : IsFiniteSubgroup (X∩Y) := by
    refine ⟨mem_inter.mpr ⟨f.left.one_mem,f.right.one_mem⟩,?_,?_⟩
    · intro a b ha hb
      exact mem_inter.mpr ⟨f.left.mul_mem (mem_inter.mp ha).1 (mem_inter.mp hb).1,
        f.right.mul_mem (mem_inter.mp ha).2 (mem_inter.mp hb).2⟩
    intro a ha
    exact mem_inter.mpr ⟨f.left.inv_mem (mem_inter.mp ha).1,f.right.inv_mem (mem_inter.mp ha).2⟩
  have hd := Subgroup.card_dvd_of_le (show hv.subgroup≤f.left.subgroup from inter_subset_left)
  rw [subgroup_card,subgroup_card,f.xl] at hd
  rcases (Nat.dvd_prime Nat.prime_five).mp hd with h|h
  · exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv.one_mem)
      (by rw [h,card_singleton])).symm
  have hx : X∩Y=X := eq_of_subset_of_card_le inter_subset_left (by rw [h,f.xl])
  have hy : X∩Y=Y := eq_of_subset_of_card_le inter_subset_right (by rw [h,f.yl])
  exact (f.distinct (hx.symm.trans hy)).elim

theorem Cross.card : (axes X Y).card=8 := by
  have hs := card_union_add_card_inter X Y
  rw [f.intersection,card_singleton,f.xl,f.yl] at hs
  rw [axes,card_erase_of_mem (mem_union_left _ f.left.one_mem)]
  omega

theorem Cross.product : X*Y=H := by
  have hu : X*Y⊆H := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
    exact f.group.mul_mem (f.xsub hx) (f.ysub hy)
  have hc : (X*Y).card=X.card*Y.card := by
    rw [card_mul_iff]
    rintro ⟨x,y⟩ h ⟨u,v⟩ h' he
    change x*y=u*v at he
    have ht : x/u=v/y := div_eq_div_iff_mul_eq_mul.mpr (he.trans (mul_comm ..))
    have hm : x/u∈X∩Y := mem_inter.mpr ⟨f.left.div_mem h.1 h'.1,by
      rw [ht];exact f.right.div_mem h'.2 h.2⟩
    rw [f.intersection,mem_singleton,div_eq_one] at hm
    subst u
    rw [mul_left_cancel he]
  exact eq_of_subset_of_card_le hu (by rw [hc,f.xl,f.yl,f.size])

end Pressure.Cover

end Directions
