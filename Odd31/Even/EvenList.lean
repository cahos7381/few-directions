/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenCentre
public import Atlas31.SporadicCensus

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

/-- Remove the centre from each of the 110 symmetric sporadic models. -/
def evenSporadics := Atlas.catalogue.map (fun P => P.erase 0)

theorem evenSporadics_length : evenSporadics.length=110 := by
  rw [evenSporadics,List.length_map,Atlas.catalogue_length]

theorem Atlas.catalogue_symmetric (hp : P ∈ Atlas.catalogue) : SymmetricAt P 0 := by
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  exact fun _ hz => by rw [add_zero,zero_sub];exact neg_doubled hz

theorem Atlas.catalogue_critical (hp : P ∈ Atlas.catalogue) : Critical P :=
  (sporadics_valid (List.mem_append_left _ hp)).1

theorem Atlas.catalogue_outside (hp : P ∈ Atlas.catalogue) : ¬FourFamilies P :=
  (sporadics_valid (List.mem_append_left _ hp)).2

theorem symmetric_sporadic_iff (h : SymmetricAt P o) :
    Critical P ∧ ¬FourFamilies P ↔ ∃ Q ∈ Atlas.catalogue, ∃ F : PlaneMap, P.image F = Q := by
  rw [sporadic_iff]
  constructor
  · rintro ⟨Q,hQ,F,hF⟩
    rcases List.mem_append.mp hQ with hq|hq
    · exact ⟨Q,hq,F,hF⟩
    exact (AsymmetricModels.no_center (P:=P) ⟨Q,hq,F,hF⟩ ⟨o,h⟩).elim
  rintro ⟨Q,hQ,F,hF⟩
  exact ⟨Q,List.mem_append_left _ hQ,F,hF⟩

theorem evenSporadics_pairwise :
    evenSporadics.Pairwise (fun P Q => ∀ F : PlaneMap, P.image F ≠ Q) := by
  rw [evenSporadics,List.pairwise_map]
  apply Atlas.catalogue_pairwise.imp_of_mem
  intro P Q hp hq h F he
  exact h F ((symmetric_erase_image (Atlas.catalogue_critical hp) (Atlas.catalogue_critical hq)
    (Atlas.catalogue_symmetric hp) (Atlas.catalogue_symmetric hq) F).mp he)

theorem evenSporadics_nodup : evenSporadics.Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply evenSporadics_pairwise.imp
  intro P Q h he
  exact h (AffineEquiv.refl ℝ ℂ) (by simpa using he)

theorem evenSporadics_injective :
    Set.InjOn affineClass (↑evenSporadics.toFinset : Set (Finset ℂ)) := by
  intro X hX Y hY h
  obtain ⟨A,hA,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hX)
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hY)
  obtain ⟨F,hF⟩ := affineClass_eq.mp h
  have he := (symmetric_erase_image (Atlas.catalogue_critical hA) (Atlas.catalogue_critical hB)
    (Atlas.catalogue_symmetric hA) (Atlas.catalogue_symmetric hB) F).mp hF
  have hh := sporadics_injective (List.mem_toFinset.mpr (List.mem_append_left _ hA))
    (List.mem_toFinset.mpr (List.mem_append_left _ hB)) (affineClass_eq.mpr ⟨F,he⟩)
  exact congrArg (fun S : Finset ℂ => S.erase 0) hh

end Directions.Critical
