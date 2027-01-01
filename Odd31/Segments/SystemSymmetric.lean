/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemCatalogue
public import Odd31.Segments.SystemAffine
public import Atlas31.SporadicMain

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The four exceptional symmetric affine classes. -/

variable {P Q : Finset ℂ}

namespace Atlas

def atIndex (i : ℕ) : Finset ℂ := catalogue[i]?.getD ∅

theorem index_eq {i : ℕ} (h : i < catalogue.length) : atIndex i = catalogue[i] := by
  rw [atIndex,List.getElem?_eq_getElem h];rfl

theorem rejected_lt {i : ℕ} (h : i ∈ rejected) : i < catalogue.length := by
  rw [catalogue_length]
  simp [rejected] at h
  omega

theorem index_card {i : ℕ} (h : i < specs.length) :
    (atIndex i).card = 2*specs[i].2.flatten.length + 1 := by
  unfold atIndex catalogue
  rw [List.getElem?_map,List.getElem?_eq_getElem h,Option.map_some,Option.getD_some]
  exact (specs_valid _ (List.getElem_mem h)).2.2

end Atlas

/-- These representatives have zero-based indices 13, 23, 41 and 89. -/
def systemObstructions := Atlas.rejected.map Atlas.atIndex

theorem obstruction_sizes : systemObstructions.map Finset.card = [15,17,23,17] := by
  change [(Atlas.atIndex 13).card,(Atlas.atIndex 23).card,(Atlas.atIndex 41).card,
    (Atlas.atIndex 89).card] = _
  rw [Atlas.index_card (i:=13) (by rw [Atlas.specs_length];decide),
    Atlas.index_card (i:=23) (by rw [Atlas.specs_length];decide),
    Atlas.index_card (i:=41) (by rw [Atlas.specs_length];decide),
    Atlas.index_card (i:=89) (by rw [Atlas.specs_length];decide)]
  rfl

theorem obstruction_pairwise :
    systemObstructions.Pairwise (fun P Q => ∀ F : PlaneMap, P.image F ≠ Q) := by
  have hs : Atlas.rejected.Pairwise (· < ·) := by decide
  apply List.pairwise_map.mpr
  apply hs.imp_of_mem
  intro i j hi hj he
  have hi' := Atlas.rejected_lt hi
  have hj' := Atlas.rejected_lt hj
  rw [Atlas.index_eq hi',Atlas.index_eq hj']
  exact List.pairwise_iff_getElem.mp Atlas.catalogue_pairwise i j hi' hj' he

theorem obstruction_mem (h : P ∈ systemObstructions) : P ∈ Atlas.catalogue := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  rw [Atlas.index_eq (Atlas.rejected_lt hi)]
  exact List.getElem_mem _

theorem obstruction_valid (h : P ∈ systemObstructions) :
    Critical P ∧ ¬ FourFamilies P ∧ HasCentre P ∧ ¬ HasCompleteSystem P := by
  have hm := obstruction_mem h
  obtain ⟨ha,hb⟩ := Atlas.catalogue_valid hm
  refine ⟨ha,hb,Atlas.catalogue_centre hm,?_⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have hh := Atlas.rejected_lt hi
  rw [Atlas.index_eq hh,Atlas.catalogue_systems i hh]
  exact fun hn => hn hi

def SystemObstruction (P : Finset ℂ) : Prop :=
  ∃ Q ∈ systemObstructions, ∃ F : PlaneMap, P.image F = Q

theorem SystemObstruction.fails (h : SystemObstruction P) : ¬ HasCompleteSystem P := by
  obtain ⟨Q,hQ,F,rfl⟩ := h
  intro hc
  exact (obstruction_valid hQ).2.2.2 (hc.image F)

theorem SystemObstruction.sporadic (h : SystemObstruction P) : Sporadic P := by
  obtain ⟨Q,hQ,F,he⟩ := h
  exact ⟨Q,List.mem_append_left _ (obstruction_mem hQ),F,he⟩

theorem SystemObstruction.centre (h : SystemObstruction P) : HasCentre P := by
  obtain ⟨Q,hQ,F,rfl⟩ := h
  exact HasCentre.pull F (obstruction_valid hQ).2.2.1

theorem obstruction_of_catalogue {F : PlaneMap} (h : P.image F ∈ Atlas.catalogue)
    (hn : ¬ HasCompleteSystem P) : SystemObstruction P := by
  have h' : ¬ HasCompleteSystem (P.image F) := by rwa [hasCompleteSystem_image_iff]
  obtain ⟨i,hi,hh⟩ := List.mem_iff_getElem.mp h
  have hi' : i ∈ Atlas.rejected := by
    rw [←hh,Atlas.catalogue_systems i hi] at h'
    exact of_not_not h'
  exact ⟨_,List.mem_map.mpr ⟨_,hi',rfl⟩,F,hh.symm.trans (Atlas.index_eq hi).symm⟩

theorem symmetric_obstruction_iff (h : Critical P) (hf : ¬ FourFamilies P)
    (hc : HasCentre P) : ¬ HasCompleteSystem P ↔ SystemObstruction P := by
  refine ⟨fun hn => ?_,SystemObstruction.fails⟩
  obtain ⟨Q,hQ,F,he⟩ := sporadic_iff.mp ⟨h,hf⟩
  rcases List.mem_append.mp hQ with hQ|hQ
  · exact obstruction_of_catalogue (F:=F) (by rwa [he]) hn
  exact (AsymmetricModels.no_center (P:=P) ⟨_,hQ,F,he⟩ hc).elim

end Directions.Critical
