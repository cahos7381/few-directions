module

public import Lift30.Background.Groups.ChainDihedral

/-!
# Separating the two possibilities for a fixed vertex
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Brace

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}
open Symmetry
theorem fixed_mem : S∈Phase.fixedSets T n F ↔ S⊆T ∧ S.card=n ∧ S.image F=S := by
  rw [Phase.fixedSets,mem_filter,mem_powersetCard,and_assoc]

theorem split_vertex (hn : 0<n) (hx : x∈T) (he : F x=x) :
    (Phase.fixedSets T n F).card=
      (Phase.fixedSets (T.erase x) n F).card+(Phase.fixedSets (T.erase x) (n-1) F).card := by
  have h₁ : (Phase.fixedSets T n F).filter (fun D => x∉D)=Phase.fixedSets (T.erase x) n F := by
    ext D
    rw [mem_filter,fixed_mem,fixed_mem,subset_erase]
    tauto
  rw [←card_filter_add_card_filter_not (s:=Phase.fixedSets T n F) (fun D => x∈D),add_comm,h₁]
  congr 1
  refine card_bij' (fun D _ => D.erase x) (fun D _ => insert x D) ?_ ?_ ?_ ?_
  · intro D hd
    rw [mem_filter,fixed_mem] at hd
    obtain ⟨⟨hs,hc,hf⟩,hh⟩ := hd
    exact fixed_mem.mpr ⟨erase_subset_erase _ hs,by rw [card_erase_of_mem hh,hc],
      by rw [image_erase F.injective,he,hf]⟩
  · intro D hd
    rw [fixed_mem,subset_erase] at hd
    obtain ⟨⟨hs,hh⟩,hc,hf⟩ := hd
    rw [mem_filter,fixed_mem]
    exact ⟨⟨insert_subset_iff.mpr ⟨hx,hs⟩,by rw [card_insert_of_notMem hh,hc];omega,
      by rw [image_insert,he,hf]⟩,mem_insert_self ..⟩
  · exact fun _ hd => insert_erase (mem_filter.mp hd).2
  exact fun _ hd => erase_insert (subset_erase.mp (fixed_mem.mp hd).1).2

end Turn.Brace

end Directions
