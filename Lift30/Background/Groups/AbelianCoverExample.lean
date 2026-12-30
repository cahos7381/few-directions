module

public import Lift30.Background.Groups.AbelianCoverCount

/-!
# The count is attained in the elementary abelian group of order twenty-five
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
theorem Cross.plane (f : Cross H X Y) : FivePlane H := by
  refine ⟨f.group,f.size,?_⟩
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp (f.product.symm.subset hz)
  rw [mul_pow,fifth_mem f.left f.xl hx,fifth_mem f.right f.yl hy,one_mul]

theorem count_equal_sets (hg : IsFiniteSubgroup H) :
    (equalSets H).card=if FivePlane H then 375 else 0 := by
  split
  · rename_i h
    exact h.count
  rename_i h
  rw [card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro A ha
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
  obtain ⟨_,_,_,_,f,-⟩ := (equality_iff hg (mem_powerset.mp h₁)).mp h₂
  exact h f.plane

abbrev Square5 := Multiplicative (ZMod 5 × ZMod 5)

theorem plane5 : FivePlane (univ : Finset Square5) := by
  refine ⟨⟨mem_univ _,fun _ _ => mem_univ _,fun _ => mem_univ _⟩,?_,?_⟩
  · simp [Square5,ZMod.card]
  intro z _
  apply Multiplicative.toAdd.injective
  have h₅ : (5 : ZMod 5)=0 := by decide
  simp [Square5,Prod.ext_iff,nsmul_eq_mul,h₅]

end Pressure.Cover

end Directions
