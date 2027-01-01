/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Specialization.TransferTests

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Transfer

/-! The unknown points on the abscissa axis and the known
template are labelled separately, even when some points coincide. -/

open Form

variable {J R I : Type*} [CommRing R] [Fintype I] [Fintype J]

def template (φ : R →+* ℂ) (X Y : J → R) := univ.image fun j => (φ (X j),φ (Y j))

def abscissa (I : Type*) (X : J → R) : I ⊕ J → Form R I :=
  Sum.elim coord (fun j => lit (X j))

def ordinate (I : Type*) (Y : J → R) : I ⊕ J → R := Sum.elim (fun _ => 0) Y

theorem scene_image (φ : R →+* ℂ) (X Y : J → R) (x : I → ℂ) :
    scene (univ.image x) (template φ X Y) =
      univ.image (node φ (abscissa I X) (ordinate I Y) x) := by
  ext p
  simp only [scene,baseline,template,mem_union,mem_image,mem_univ,true_and]
  constructor
  · rintro (⟨a,⟨i,rfl⟩,rfl⟩|⟨j,rfl⟩)
    · exact ⟨Sum.inl i,by simp [node,abscissa,ordinate]⟩
    exact ⟨Sum.inr j,by simp [node,abscissa,ordinate]⟩
  rintro ⟨(i|j),rfl⟩
  · exact Or.inl ⟨x i,⟨i,rfl⟩,by simp [node,abscissa,ordinate]⟩
  exact Or.inr ⟨j,by simp [node,abscissa,ordinate]⟩

def marks (R I : Type*) [CommRing R] [Fintype I] : Finset (Form R I) :=
  univ.image (coord (R:=R)) ∪ univ.image (fun i => diff (coord i) (lit 1))

def board (I : Type*) [Fintype I] (X Y : J → R) :=
  tests (abscissa I X) (ordinate I Y) ∪ marks R I

variable {φ ψ : R →+* ℂ} {x y : I → ℂ} {X Y : J → R}
  (h : Agrees (board I X Y) φ ψ x y)

include h

theorem Agrees.geometry :
    Agrees (tests (abscissa I X) (ordinate I Y)) φ ψ x y :=
  fun f hf => h f (mem_union_left _ hf)

theorem Agrees.card : (univ.image x).card=(univ.image y).card := by
  refine image_count _ _ _ fun i j => ?_
  simpa only [abscissa,Sum.elim_inl,eval_coord] using
    h.geometry.horizontal (Sum.inl i) (Sum.inl j)

theorem Agrees.zero : 0∈univ.image x ↔ 0∈univ.image y := by
  simp only [mem_image,mem_univ,true_and]
  refine exists_congr fun i => ?_
  simpa only [eval_coord] using
    h (coord i) (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _))))

theorem Agrees.one : 1∈univ.image x ↔ 1∈univ.image y := by
  simp only [mem_image,mem_univ,true_and]
  refine exists_congr fun i => ?_
  simpa only [eval_diff,eval_coord,eval_lit,map_one,sub_eq_zero] using
    h (diff (coord i) (lit 1))
      (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _))))

theorem Agrees.direction_card :
    (directions (scene (univ.image x) (template φ X Y))).card=
      (directions (scene (univ.image y) (template ψ X Y))).card := by
  rw [scene_image,scene_image]
  exact h.geometry.count

theorem Agrees.price :
    excess (univ.image x) (template φ X Y)=excess (univ.image y) (template ψ X Y) := by
  rw [excess,excess,h.direction_card,h.card]

end Directions.Critical.ComplexGap.Transfer
