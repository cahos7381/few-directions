module

public import Directions.NearMinimum.ShortRowsComplete

/-!
# Families of ordered triangles without fixed row indices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}

namespace Library
open RimRows ManyRim
variable {L₀ L₁ : Finset Tri} {h : ℕ}

def charted (P : Finset ℂ) (L : Finset Tri) := L.biUnion (base P)

def shapeRow (u v a : ℂ) : Tri := ⟨a,u*a,v*a⟩

def orbit (u v : ℂ) (A : Finset ℂ) := A.image (shapeRow u v)

theorem orbit_size (u v : ℂ) (A : Finset ℂ) : (orbit u v A).card=A.card :=
  card_image_of_injective _ (fun _ _ h => congrArg Tri.a h)

theorem indexed (hg : General P) (ha : ∀ a ∈ L₀, a.Proper P) :
    ∃ I T, Config P I T ∧ I.card=L₀.card ∧ colors P I T=charted P L₀ := by
  let T (i : ℕ) := if hi : i<L₀.card then (L₀.equivFin.symm ⟨i,hi⟩).val else (⟨0,0,0⟩ : Tri)
  let I := range L₀.card
  have hh (i) (hi : i ∈ I) :
      T i=(L₀.equivFin.symm ⟨i,mem_range.mp hi⟩).val := dite_eq_left _
  have hu : Set.InjOn T ↑I := by
    intro i hi j hj h
    rw [hh i hi,hh j hj] at h
    exact congrArg Fin.val (L₀.equivFin.symm.injective (Subtype.ext h))
  have hs (i) (hi : i ∈ I) : T i ∈ L₀ := by rw [hh i hi];exact Subtype.property _
  have ht : I.image T=L₀ := eq_of_subset_of_card_le (image_subset_iff.mpr hs)
    (by rw [card_image_of_injOn hu,card_range])
  refine ⟨I,T,⟨hg,fun i hi => ha _ (hs i hi),hu⟩,card_range _,?_⟩
  apply Subset.antisymm
  · intro w hw
    obtain ⟨e,he,rfl⟩ := mem_image.mp hw
    obtain ⟨hi,hp,hn⟩ := at_row.mp he
    exact mem_biUnion.mpr ⟨_,hs _ hi,mem_image_of_mem _ (mem_sdiff.mpr ⟨hp,hn⟩)⟩
  intro w hw
  obtain ⟨a,ha,hw⟩ := mem_biUnion.mp hw
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (ht.symm.subset ha)
  exact pair_sub _ hi hw

end Library

end CompleteViews

end Directions
