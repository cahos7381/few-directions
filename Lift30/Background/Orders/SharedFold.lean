module

public import Lift30.Background.Orders.SharedGap

/-!
# Representatives selected by reflecting the second colour
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third Trim

variable {P Q A B I U : Finset ℂ} {p q x u v : ℂ} {n D h : ℕ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

def side (P A : Finset ℂ) := (P \ A).erase 0

def folded (P Q A B : Finset ℂ) := side P A ∪ negs (side Q B)

def doublets (P Q A B : Finset ℂ) := side P A ∩ negs (side Q B)

theorem Near.side_info (a : Near P Q A B n D C₀) (hp : p ∈ side P A) :
    p ∈ P ∧ p ≠ 0 ∧ ‖p‖ ≠ 1 :=
  ⟨(mem_sdiff.mp (mem_erase.mp hp).2).1,(mem_erase.mp hp).1,
    a.main.offCurve _ (a.missing (mem_erase.mp hp).2)⟩

theorem Near.folding_sub (a : Near P Q A B n D C₀) :
    side P A ∪ side Q B = ((P ∪ Q) \ (A ∪ B)).erase 0 := by
  ext p
  constructor
  · intro hp
    rcases mem_union.mp hp with hp|hp
    · exact mem_erase.mpr ⟨(mem_erase.mp hp).1,a.missing (mem_erase.mp hp).2⟩
    have he := a.swap.missing (mem_erase.mp hp).2
    rw [union_comm Q P,union_comm B A] at he
    exact mem_erase.mpr ⟨(mem_erase.mp hp).1,he⟩
  intro hp
  obtain ⟨h₀,he⟩ := mem_erase.mp hp
  obtain ⟨hu,hv⟩ := mem_sdiff.mp he
  rcases mem_union.mp hu with hu|hu
  · exact mem_union_left _ (mem_erase.mpr ⟨h₀,mem_sdiff.mpr ⟨hu,fun h => hv (mem_union_left _ h)⟩⟩)
  exact mem_union_right _ (mem_erase.mpr ⟨h₀,mem_sdiff.mpr ⟨hu,fun h => hv (mem_union_right _ h)⟩⟩)

theorem Near.distinct (a : Near P Q A B n D C₀) (l : Layers A B h u v) (hh : Odd h)
    (hp : p ∈ side P A) : -p ∉ P ∧ p ∉ Q := by
  obtain ⟨hp,h₀,ho⟩ := a.side_info hp
  refine ⟨fun he => Nat.not_even_iff_odd.mpr hh (a.same_side l hp he h₀ ho),fun he => h₀ ?_⟩
  exact mem_singleton.mp (a.odd_inter l hh (mem_inter.mpr ⟨hp,he⟩))

theorem Near.fold_inj (a : Near P Q A B n D C₀) (l : Layers A B h u v) (hh : Odd h) :
    Set.InjOn symmetry ↑(folded P Q A B) := by
  intro p hp q hq he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|rfl
  · exact he
  rcases mem_union.mp hp with hp|hp <;> rcases mem_union.mp hq with hq|hq
  · exact ((a.distinct l hh hq).1 (a.side_info hp).1).elim
  · exact ((a.distinct l hh hp).2 (a.swap.side_info (mem_negs.mp hq)).1).elim
  · rw [mem_negs,neg_neg] at hp
    exact ((a.distinct l hh hq).2 (a.swap.side_info hp).1).elim
  rw [mem_negs,neg_neg] at hp
  exact ((a.swap.distinct l.swap hh hp).1 (a.swap.side_info (mem_negs.mp hq)).1).elim

theorem Near.fold_card (a : Near P Q A B n D C₀) (l : Layers A B h u v) (hh : Odd h) :
    (folded P Q A B).card = D-1 := by
  have he := a.main.almost_full a.near
  rw [←a.folding_sub,image_union] at he
  rw [←card_image_of_injOn (a.fold_inj l hh),folded,image_union,negs,image_image]
  simp only [Function.comp_def,symmetry,neg_sq]
  exact he

theorem Near.fold_pairs (a : Near P Q A B n D C₀) (l : Layers A B h u v) (hh : Odd h) :
    ((P ∪ Q) \ (A ∪ B)).card =
      D-1+(doublets P Q A B).card+(if 0 ∈ P ∪ Q then 1 else 0) := by
  have hd : Disjoint (side P A) (side Q B) := disjoint_left.mpr
    (fun _ hp hq => (a.distinct l hh hp).2 (a.swap.side_info hq).1)
  have he := congrArg Finset.card a.folding_sub
  rw [card_union_of_disjoint hd] at he
  have hs := card_union_add_card_inter (side P A) (negs (side Q B))
  rw [←folded,←doublets,a.fold_card l hh,negs_size] at hs
  have hz : 0 ∉ A ∪ B := fun hm => unit_ne (a.main.onCurve _ hm) rfl
  by_cases ht : 0 ∈ P ∪ Q
  · rw [ite_eq_left ht]
    have := card_erase_add_one (mem_sdiff.mpr ⟨ht,hz⟩)
    omega
  rw [ite_eq_right ht]
  rw [erase_eq_of_notMem (show 0 ∉ (P ∪ Q) \ (A ∪ B) from fun h => ht (mem_sdiff.mp h).1)] at he
  omega

end Duo

end Directions
