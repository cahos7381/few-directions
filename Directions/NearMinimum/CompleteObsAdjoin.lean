module

public import Directions.NearMinimum.CompleteObsProducts

/-!
# Adding a generic opposite pair costs precisely one column
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace RimRows

open Views.Spread LinearBound CompleteViews
open scoped Classical

variable {P A B X Y S : Finset ℂ} {a b : Tri} {x y z p q u v w : ℂ}
    {I J : Finset ℕ} {T : ℕ → Tri} {i j n m r h D H L N Q C k t s d g : ℕ}
namespace Rows
variable (rows : Rows h I T)
include rows

theorem negative (hi : i ∈ I) (p : ℂ) : ∃ j ∈ I, ink (T i) (-p) = ink (T j) p := by
  have ha : (T i).a ∈ CompleteViews.roots I T := mem_image_of_mem _ hi
  obtain ⟨j,hj,he⟩ := mem_image.mp (rows.signs _ ha)
  obtain ⟨u,v,_,_,ht⟩ := rows.orbit
  change (T j).a = -(T i).a at he
  refine ⟨j,hj,?_⟩
  simp only [ink,(ht i hi).1,(ht i hi).2,(ht j hj).1,(ht j hj).2,he,
    mul_neg,Filling.neg_fan]

theorem adjoin (hp : Built P h t) (hf : Fresh (insert 0 P) p) :
    (colors (insert (-p) (insert p P)) I T).card = (colors P I T).card + I.card := by
  obtain ⟨_,hn,_⟩ := pair_notMem hp.symm hf
  have hs := rows.config hp.gen hp.sub
  have hne (i) (hi : i ∈ I) : p ∉ (T i).pts := fun he => hn (Tri.mem (hs.proper i hi) he)
  have he : colors (insert (-p) (insert p P)) I T = colors P I T ∪ column I T p := by
    apply Subset.antisymm
    · intro w hw
      obtain ⟨⟨i,x⟩,he,rfl⟩ := mem_image.mp hw
      obtain ⟨hi,hx,hx'⟩ := at_row.mp he
      change x ∈ insert (-p) (insert p P) at hx
      simp only [mem_insert] at hx
      rcases hx with rfl|rfl|hx
      · exact mem_union_right _ (mem_image.mpr (by
          obtain ⟨j,hj,he⟩ := rows.negative hi p
          exact ⟨j,hj,he.symm⟩))
      · exact mem_union_right _ (mem_image_of_mem _ hi)
      exact mem_union_left _ (in_colors hi hx hx')
    apply union_subset
    · intro w hw
      obtain ⟨e,he,rfl⟩ := mem_image.mp hw
      obtain ⟨hi,hx,hx'⟩ := at_row.mp he
      exact in_colors hi (mem_insert_of_mem (mem_insert_of_mem hx)) hx'
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact in_colors hi (mem_insert_of_mem (mem_insert_self ..)) (hne i hi)
  have hd : Disjoint (colors P I T) (column I T p) := by
    apply disjoint_left.mpr
    intro w hw hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨e,he,heq⟩ := mem_image.mp hw
    obtain ⟨hj,hx,hx'⟩ := at_row.mp he
    apply hf.2 _ (mem_insert_of_mem (hs.proper i hi).1)
    have hh : fan e.2 (T e.1).a=fan p (T i).a := congrArg Prod.fst heq
    rw [←hh]
    exact codes_mono (subset_insert ..) (code_sub_mem (hs.proper _ hj).1 hx
      (Tri.outside hx').1.symm)
  have hi : Set.InjOn (fun i => ink (T i) p) ↑I := by
    intro i hi j hj h
    exact rows.injective hi hj (hf.inj (mem_insert_of_mem (hs.proper _ hi).1)
      (mem_insert_of_mem (hs.proper _ hj).1) (congrArg Prod.fst h))
  rw [he,card_union_of_disjoint hd,column,card_image_of_injOn hi]

end Rows

end RimRows

end Directions
