module

public import Lift30.Background.Results.JamisonRootPeriods

/-!
# A finite translational partition and its difference test
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell.Flow

open scoped Classical Pointwise
variable {G : Type*} [AddCommGroup G] {A B W : Finset G} {x y z a b c : G}
  {n k l p i j N r : ℕ}
variable {C : Set (Grid r)} {D : Set (Space r p)}
def partitionBy (A B : Finset G) := ∀ x, ∃! a, a∈A ∧ x-a∈B

variable (h : partitionBy A B)
include h

theorem partitionBy.onto (x : G) : ∃ a∈A, ∃ b∈B, a+b=x := by
  obtain ⟨a,⟨ha,hb⟩,-⟩ := h x
  exact ⟨a,ha,_,hb,add_sub_cancel ..⟩

theorem partitionBy.unique {u v : G} (ha : a∈A) (hb : b∈A) (hu : u∈B) (hv : v∈B)
    (he : a+u=b+v) : a=b ∧ u=v := by
  have hs := (h (a+u)).unique (y₁:=a) (y₂:=b) ⟨ha,by simpa⟩ ⟨hb,by rw [he,add_sub_cancel_left];exact hv⟩
  exact ⟨hs,add_left_cancel (hs ▸ he : b+u=b+v)⟩

theorem partitionBy.diff (hx : x∈B) (hy : y∈B)
    (hv : ∃ a∈A, ∃ b∈A, x-y=a-b) : x-y=0 := by
  obtain ⟨a,ha,b,hb,he⟩ := hv
  have ht : b+x=a+y := by rw [sub_eq_iff_eq_add.mp he];abel
  exact sub_eq_zero.mpr (h.unique hb ha hx hy ht).2

theorem partitionBy.count [Fintype G] : A.card*B.card=Fintype.card G := by
  rw [←card_product,←card_univ]
  refine card_bij (fun v _ => v.1+v.2) (fun _ _ => mem_univ _) ?_ ?_
  · rintro ⟨a,x⟩ ha ⟨b,y⟩ hb he
    obtain ⟨h₁,h₂⟩ := h.unique (mem_product.mp ha).1 (mem_product.mp hb).1
      (mem_product.mp ha).2 (mem_product.mp hb).2 he
    exact Prod.ext h₁ h₂
  intro x _
  obtain ⟨a,ha,b,hb,he⟩ := h.onto x
  exact ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,he⟩

omit h
def piece (r p : ℕ) := (tile r).image (reduce r p)

theorem covers.finite (hc : covers D) {X : Finset (Space r p)} (he : (↑X : Set _)=D) :
    partitionBy (piece r p) X := by
  intro x
  obtain ⟨a,⟨ha,hv⟩,hu⟩ := hc x
  refine ⟨reduce r p a,⟨mem_image_of_mem _ ha,?_⟩,?_⟩
  · rwa [←he,mem_coe] at hv
  rintro b ⟨hb,hy⟩
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  rw [hu v ⟨hv,by rwa [←he,mem_coe]⟩]

theorem covers.card [NeZero p] (hc : covers D) {X : Finset (Space r p)}
    (he : (↑X : Set _)=D) (hr : 0<r) :
    (1+2*r*(r-1))*X.card=p^r := by
  obtain ⟨u,⟨-,hu⟩,-⟩ := hc 0
  have hj : Set.InjOn (reduce r p) (↑(tile r)) := by
    intro a ha b hb hv
    let x := reduce r p a+(0-reduce r p u)
    have ht : x-reduce r p a∈D := by simpa [x] using hu
    exact (hc x).unique ⟨ha,ht⟩ ⟨hb,by rwa [←hv]⟩
  have hk := (hc.finite he).count
  rwa [piece,card_image_of_injOn hj,tile_size hr,Fintype.card_fun,
    Fintype.card_fin,ZMod.card] at hk

end Shell.Flow

end Directions
