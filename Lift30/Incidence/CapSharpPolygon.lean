/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapSharpDelete
public import Lift30.Background.Structure.StableCount

/-!
# Restoring the missing antipodes without changing the directions

The same reduced set works for a paired extension with or without its centre.
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift.CapSharp

open LinearBound Trim
variable {P A : Finset ℂ} {x y : ℂ} {D h : ℕ}

/-- A full set of exceptional pairs on an even polygonal layer.
The origin may or may not belong to the set. -/
structure Extreme (P A : Finset ℂ) (D h : ℕ) : Prop where
  pos : 0 < h
  even : Even h
  layer : OneLayer A h
  sub : A ⊆ P
  off : ∀ x ∈ P \ A, ‖x‖ ≠ 1
  symm : SymmetricAtZero (P \ A)
  outer : ((P \ A).erase 0).card = 2*(D-1)

def completed (P A : Finset ℂ) := both A ∪ (P \ A).erase 0

namespace Extreme

theorem units (g : Extreme P A D h) : Phase.UnitSet (both A) :=
  fun _ hx => roots_unit g.pos (Trim.double g.pos g.even g.layer.sub hx)

theorem old (g : Extreme P A D h) : codes (both A) = codes A := by
  refine Subset.antisymm ?_ (codes_mono subset_union_left)
  rw [Trim.old g.pos g.even g.layer]
  intro d hd
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_codes.mp hd
  rw [code_chord (g.units _ hx) (g.units _ hy) hne]
  have hs := Trim.double g.pos g.even g.layer.sub
  exact Moving.neg_root g.pos g.even (mul_mem_roots g.pos (hs hx) (hs hy))

theorem sub_trim (g : Extreme P A D h) : A ⊆ P.erase 0 :=
  fun _ hx => mem_erase.mpr ⟨unit_ne (roots_unit g.pos (g.layer.sub hx)),g.sub hx⟩

theorem sub_completed (_g : Extreme P A D h) : P.erase 0 ⊆ completed P A := by
  intro x hx
  obtain ⟨hz,hx⟩ := mem_erase.mp hx
  by_cases ha : x ∈ A
  · exact mem_union_left _ (mem_both.mpr (Or.inl ha))
  exact mem_union_right _ (mem_erase.mpr ⟨hz,mem_sdiff.mpr ⟨hx,ha⟩⟩)

theorem with_center (g : Extreme P A D h) : P ⊆ insert 0 (completed P A) := by
  intro x hx
  by_cases hz : x = 0
  · exact mem_insert.mpr (Or.inl hz)
  exact mem_insert_of_mem (g.sub_completed (mem_erase.mpr ⟨hz,hx⟩))

theorem pair (g : Extreme P A D h) : SymmetricAtZero ((P \ A).erase 0) := by
  intro x hx
  obtain ⟨hn,hx⟩ := mem_erase.mp hx
  exact mem_erase.mpr ⟨neg_ne_zero.mpr hn,g.symm _ hx⟩

theorem extended (g : Extreme P A D h) : Extended (both A) (completed P A) (D-1) := by
  refine ⟨both_symm _,g.units.general,?_,?_,subset_union_left,?_⟩
  · intro x hx
    exact mem_union.mpr ((mem_union.mp hx).imp (both_symm _ _) (g.pair _))
  · intro hz
    exact (mem_union.mp hz).elim (fun h => unit_ne (g.units _ h) rfl) (fun h => (mem_erase.mp h).1 rfl)
  have hd : Disjoint (both A) ((P \ A).erase 0) :=
    disjoint_left.mpr fun x hx hy => g.off x (mem_erase.mp hy).2 (g.units _ hx)
  rw [completed,card_union_of_disjoint hd,g.outer]

theorem restored (g : Extreme P A D h) : completed P A = both (P.erase 0) := by
  ext x
  rw [mem_both]
  constructor
  · intro hx
    rcases mem_union.mp hx with hx|hx
    · exact (mem_both.mp hx).imp (fun h => g.sub_trim h) (fun h => g.sub_trim h)
    exact Or.inl (erase_subset_erase _ sdiff_subset hx)
  rintro (hx|hx)
  · exact g.sub_completed hx
  simpa using g.extended.symm _ (g.sub_completed hx)

theorem cross (g : Extreme P A D h) (hx : x ∈ both A) (hy : y ∈ (P \ A).erase 0)
    (hne : x ≠ y) : code (x-y) ∈ codes (P.erase 0) := by
  have hs : (P \ A).erase 0 ⊆ P.erase 0 := erase_subset_erase _ sdiff_subset
  rcases mem_both.mp hx with hx|hx
  · exact code_sub_mem (g.sub_trim hx) (hs hy) hne
  have hc := code_sub_mem (hs (g.pair _ hy)) (g.sub_trim hx) (neg_inj.not.mpr hne.symm)
  rwa [neg_sub_neg] at hc

theorem trim_codes (g : Extreme P A D h) : codes (completed P A) = codes (P.erase 0) := by
  refine Subset.antisymm ?_ (codes_mono g.sub_completed)
  intro d hd
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_codes.mp hd
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact codes_mono g.sub_trim (g.old ▸ code_sub_mem hx hy hne)
  · exact g.cross hx hy hne
  · rw [code_sub_swap]
    exact g.cross hy hx hne.symm
  exact codes_mono (erase_subset_erase _ sdiff_subset) (code_sub_mem hx hy hne)

theorem equal_codes (g : Extreme P A D h) : codes P = codes (completed P A) := by
  refine Subset.antisymm ?_ ?_
  · exact (codes_mono g.with_center).trans (center_codes g.extended.symm g.extended.zero).le
  rw [g.trim_codes]
  exact codes_mono (erase_subset ..)

theorem invariant (g : Extreme P A D h) :
    codes (P.erase 0) = codes P ∧ codes (insert 0 P) = codes P := by
  refine ⟨g.trim_codes.symm.trans g.equal_codes.symm,Subset.antisymm ?_ (codes_mono (subset_insert ..))⟩
  exact (codes_mono (insert_subset (mem_insert_self ..) g.with_center)).trans
    ((center_codes g.extended.symm g.extended.zero).trans g.equal_codes.symm).le

end Extreme
end Directions.BandGap.Lift.CapSharp
