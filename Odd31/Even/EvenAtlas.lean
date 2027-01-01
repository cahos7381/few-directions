/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenList

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

/-- The symmetric even counterparts of the four odd families. -/
def EvenFamilies (P : Finset ℂ) : Prop :=
  ∃ o : ℂ, o ∉ P ∧ SymmetricAt P o ∧ FourFamilies (insert o P)

def EvenSporadic (P : Finset ℂ) : Prop :=
  ∃ Q ∈ evenSporadics, ∃ F : PlaneMap, P.image F = Q

theorem EvenFamilies.valid (h : EvenFamilies P) : EvenCritical P ∧ HasCentre P := by
  obtain ⟨o,hn,ho,hf⟩ := h
  exact ⟨Completion.even ⟨hn,hf.critical⟩,o,ho⟩

theorem evenFamilies_iff (hp : EvenCritical P) (h : SymmetricAt P o) :
    EvenFamilies P ↔ FourFamilies (insert o P) := by
  constructor
  · rintro ⟨u,_,hu,hf⟩
    rwa [h.unique hu hp.nonempty]
  exact fun hf => ⟨o,h.notMem_of_even hp.even,h,hf⟩

theorem evenSporadics_valid (hp : P ∈ evenSporadics) :
    EvenCritical P ∧ SymmetricAt P 0 ∧ ¬EvenFamilies P := by
  obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp hp
  have h := Atlas.catalogue_symmetric hQ
  have hc := Atlas.catalogue_critical hQ
  have h₀ := h.mem_of_odd hc.odd
  have he := hc.erase_even h₀
  refine ⟨he,h.erase,?_⟩
  rw [evenFamilies_iff he h.erase,insert_erase h₀]
  exact Atlas.catalogue_outside hQ

theorem EvenFamilies.image (h : EvenFamilies P) (F : PlaneMap) :
    EvenFamilies (P.image F) := by
  obtain ⟨o,hn,ho,hf⟩ := h
  refine ⟨F o,?_,ho.image F,?_⟩
  · rw [mem_image]
    simpa [F.injective.eq_iff] using hn
  rw [←image_insert]
  apply FourFamilies.pull F.symm
  rwa [image_affine_symm]

theorem EvenSporadic.valid (h : EvenSporadic P) :
    EvenCritical P ∧ HasCentre P ∧ ¬EvenFamilies P := by
  obtain ⟨Q,hQ,F,hF⟩ := h
  obtain ⟨hc,hs,hn⟩ := evenSporadics_valid hQ
  have hi : (Q.image F.symm)=P := by rw [←hF,image_affine_symm]
  exact ⟨hi ▸ hc.image F.symm,⟨_,hi ▸ hs.image F.symm⟩,fun hf => hn (hF ▸ hf.image F)⟩

theorem even_sporadic_iff :
    EvenCritical P ∧ HasCentre P ∧ ¬EvenFamilies P ↔ EvenSporadic P := by
  refine ⟨?_,EvenSporadic.valid⟩
  rintro ⟨hp,⟨o,h⟩,hf⟩
  change SymmetricAt P o at h
  rw [evenFamilies_iff hp h] at hf
  have hc := (h.completion hp).2
  obtain ⟨Q,hQ,F,hF⟩ := (symmetric_sporadic_iff h.insert).mp ⟨hc,hf⟩
  have he := (symmetric_erase_image hc (Atlas.catalogue_critical hQ) h.insert
    (Atlas.catalogue_symmetric hQ) F).mpr hF
  rw [erase_insert (h.notMem_of_even hp.even)] at he
  exact ⟨_,List.mem_map.mpr ⟨_,hQ,rfl⟩,F,he⟩

theorem even_centred_classification :
    EvenCritical P ∧ HasCentre P ↔ EvenFamilies P ∨ EvenSporadic P := by
  constructor
  · rintro ⟨hp,hs⟩
    by_cases he : EvenFamilies P
    · exact Or.inl he
    exact Or.inr (even_sporadic_iff.mp ⟨hp,hs,he⟩)
  rintro (hf|he)
  · exact hf.valid
  exact ⟨he.valid.1,he.valid.2.1⟩

theorem unique_even_sporadic (hp : EvenCritical P) (hs : HasCentre P) (hf : ¬EvenFamilies P) :
    ∃! Q, Q ∈ evenSporadics ∧ ∃ F : PlaneMap, P.image F = Q := by
  obtain ⟨Q,hQ,hF⟩ := even_sporadic_iff.mp ⟨hp,hs,hf⟩
  refine ⟨Q,⟨hQ,hF⟩,?_⟩
  intro R hR
  exact evenSporadics_injective (List.mem_toFinset.mpr hR.1) (List.mem_toFinset.mpr hQ)
    ((affineClass_eq.mpr hR.2).symm.trans (affineClass_eq.mpr hF))

end Directions.Critical
