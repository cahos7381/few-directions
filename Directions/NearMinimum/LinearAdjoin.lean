module

public import Directions.NearMinimum.TwinTest
public import Directions.Occupancy.Fresh
public import Directions.Occupancy.PairedCharges
public import Directions.NearMinimum.ManyInterior

/-!
# Adding an antipodal pair with a prescribed number of new slopes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound

variable {P : Finset ℂ} {p x : ℂ}

def SymmetricAtZero (P : Finset ℂ) : Prop := ∀ x ∈ P, -x ∈ P

theorem opposite_axis (hp : p ≠ 0) : fan (-p) p = fan p 0 := by
  rw [fan,fan,code_sub_swap,Chord.pole_code hp,zero_sub,code_neg]

theorem pair_notMem (hs : SymmetricAtZero P) (hf : Fresh (insert 0 P) p) :
    p ≠ 0 ∧ p ∉ P ∧ -p ∉ insert p P := by
  have hp : p ≠ 0 := fun h => hf.1 (mem_insert.mpr (Or.inl h))
  have hn : p ∉ P := fun h => hf.1 (mem_insert_of_mem h)
  refine ⟨hp,hn,?_⟩
  intro h
  rcases mem_insert.mp h with he|he
  · exact hp (neg_eq_self.mp he)
  exact hn (by simpa using hs _ he)

theorem general_pair (hg : General P) (hs : SymmetricAtZero P) (hz : 0 ∉ P)
    (hf : Fresh (insert 0 P) p) : General (insert (-p) (insert p P)) := by
  have hp := (pair_notMem hs hf).1
  have hi := hf.inj
  have hd (x) (hx : x ∈ P) : fan (-p) p ≠ fan (-p) x := by
    rw [opposite_axis hp,←Filling.neg_fan]
    intro he
    have hh := hi (mem_insert_self ..) (mem_insert_of_mem (hs x hx)) he
    exact hz (hh.symm ▸ hs x hx)
  apply Twin.general_add (Twin.general_add hg (hi.mono (coe_subset.mpr (subset_insert ..))))
  intro x hx y hy he
  rcases mem_insert.mp hx with rfl|hx
  · exact ((mem_insert.mp hy).resolve_right (fun hy => hd _ hy he)).symm
  rcases mem_insert.mp hy with h|hy
  · rw [h] at he
    exact (hd _ hx he.symm).elim
  rw [←Filling.neg_fan,←Filling.neg_fan] at he
  exact neg_injective (hi (mem_insert_of_mem (hs _ hx)) (mem_insert_of_mem (hs _ hy)) he)

theorem pair_codes (hs : SymmetricAtZero P) (hf : Fresh (insert 0 P) p) :
    codes (insert (-p) (insert p P)) = codes P ∪ (insert 0 P).image (fan p) := by
  obtain ⟨hp,hn,hn'⟩ := pair_notMem hs hf
  rw [codes_insert hn',codes_insert hn,image_insert,image_insert,opposite_axis hp]
  have hsub : P.image (fan (-p)) ⊆ P.image (fan p) := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact mem_image.mpr ⟨-x,hs _ hx,Filling.neg_fan p x⟩
  ext d
  simp only [mem_union,mem_insert]
  exact ⟨fun h => h.elim (fun hh => hh.imp_right Or.inr)
    (fun hh => Or.inr (hh.imp_right (@hsub d))),by tauto⟩

theorem pair_count (hs : SymmetricAtZero P) (hz : 0 ∉ P) (hf : Fresh (insert 0 P) p) :
    (lines (insert (-p) (insert p P))).card = (lines P).card + P.card+1 := by
  have hd : Disjoint (codes P) ((insert 0 P).image (fan p)) := by
    apply disjoint_left.mpr
    intro d hd hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz'
    exact hf.2 x hx (codes_mono (subset_insert ..) hd)
  rw [card_lines,card_lines,pair_codes hs hf,card_union_of_disjoint hd,card_image_of_injOn hf.inj,
    card_insert_of_notMem hz,add_assoc]

end LinearBound

end Directions
