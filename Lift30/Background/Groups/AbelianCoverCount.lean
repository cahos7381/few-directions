module

public import Lift30.Background.Groups.AbelianCoverRecovery

/-!
# Exactly three hundred and seventy-five labelled sets in the plane of order five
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
def equalSets (H : Finset G) := H.powerset.filter fun A =>
  8≤A.card ∧ restricted A=H ∧ 2*H.card+2*A.card=A.card^2+2

def grid (H : Finset G) := H ×ˢ (pencil H).powersetCard 2

def lay (u : G × Finset (Finset G)) := translate u.1 ((u.2.biUnion id).erase 1)

theorem lay_pair (p : G) (X Y : Finset G) :
    lay (p,{X,Y})=translate p (axes X Y) := by
  have hh : ({X,Y} : Finset (Finset G)).biUnion id=X∪Y := by
    ext x
    simp
  exact congrArg (fun t => translate p (t.erase 1)) hh

theorem Cross.grid_mem (f : Cross H X Y) (hp : p∈H) : (p,{X,Y})∈grid H := by
  rw [grid,mem_product,mem_powersetCard]
  refine ⟨hp,?_,?_⟩
  · exact insert_subset_iff.mpr ⟨in_pencil f.left f.xl f.xsub,
      singleton_subset_iff.mpr (in_pencil f.right f.yl f.ysub)⟩
  change ({X,Y} : Finset (Finset G)).card=2
  rw [card_insert_of_notMem (by simpa using f.distinct : X∉({Y}:Finset (Finset G))),
    card_singleton]

theorem grid_surj (hg : IsFiniteSubgroup H) : equalSets H⊆(grid H).image lay := by
  intro A ha
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
  obtain ⟨p,hp,X,Y,f,rfl⟩ := (equality_iff hg (mem_powerset.mp h₁)).mp h₂
  exact mem_image.mpr ⟨(p,{X,Y}),f.grid_mem hp,lay_pair ..⟩

variable (f : FivePlane H)
include f

theorem FivePlane.read_pair {S : Finset (Finset G)} (hs : S∈(pencil H).powersetCard 2) :
    ∃ X Y, Cross H X Y ∧ S={X,Y} := by
  obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hs
  obtain ⟨X,Y,hn,rfl⟩ := card_eq_two.mp h₂
  obtain ⟨hx,hy⟩ := insert_subset_iff.mp h₁
  obtain ⟨hg,hl,hu⟩ := f.member hx
  obtain ⟨hg',hl',hu'⟩ := f.member (singleton_subset_iff.mp hy)
  exact ⟨X,Y,⟨hg,hg',hl,hl',hu,hu',hn,f.size,f.group⟩,rfl⟩

theorem FivePlane.catalogue : equalSets H=(grid H).image lay := by
  apply Subset.antisymm (grid_surj f.group)
  apply image_subset_iff.mpr
  rintro ⟨p,S⟩ h
  obtain ⟨hp,hS⟩ := mem_product.mp h
  obtain ⟨X,Y,hx,rfl⟩ := f.read_pair hS
  rw [lay_pair,equalSets,mem_filter,mem_powerset]
  have hu : translate p (axes X Y)⊆H :=
    image_subset_iff.mpr fun _ hz => f.group.mul_mem hp (hx.contains hz)
  exact ⟨hu,(equality_iff f.group hu).mpr ⟨p,hp,X,Y,hx,rfl⟩⟩

theorem FivePlane.count : (equalSets H).card=375 := by
  have hi : Set.InjOn (lay (G:=G)) (↑(grid H)) := by
    rintro ⟨p,S⟩ h ⟨q,T⟩ h' he
    obtain ⟨hp,hS⟩ := mem_product.mp h
    obtain ⟨hq,hT⟩ := mem_product.mp h'
    obtain ⟨X,Y,hx,rfl⟩ := f.read_pair hS
    obtain ⟨U,V,hu,rfl⟩ := f.read_pair hT
    rw [lay_pair,lay_pair] at he
    obtain ⟨h₁,h₂⟩ := hx.unique hu hp hq he
    exact Prod.ext h₁ h₂
  rw [f.catalogue,card_image_of_injOn hi,grid,card_product,card_powersetCard,f.size,f.six]
  decide

end Pressure.Cover

end Directions
