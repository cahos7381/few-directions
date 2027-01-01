/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenCensus
public import Odd31.Index.FamilyEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace FamilyKey

theorem symmetric (k : FamilyKey) : SymmetricAt k.model 0 := by
  intro z hz
  rw [add_zero,zero_sub]
  cases k with
  | pencil => exact neg_doubled hz
  | cross => exact neg_doubled hz
  | rows => exact neg_doubled hz
  | polygon s hs =>
    rcases mem_insert.mp hz with rfl|hz
    · simpa using hz
    apply mem_insert_of_mem
    have he : Even (2*s) := ⟨s,by omega⟩
    have hp : 0 < 2*s := by omega
    rwa [mem_roots hp,he.neg_pow,←mem_roots hp]

def evenModel (k : FamilyKey) : Finset ℂ := k.model.erase 0

def EvenRealizes (k : FamilyKey) (P : Finset ℂ) : Prop :=
  ∃ F : PlaneMap, P.image F = k.evenModel

theorem evenModel_valid (k : FamilyKey) : EvenFamilies k.evenModel := by
  refine ⟨0,notMem_erase _ _,k.symmetric.erase,?_⟩
  rw [evenModel,insert_erase k.balanced.mem]
  exact k.realizes_self.four

theorem even_model_equiv_iff (k l : FamilyKey) :
    (∃ F : PlaneMap, k.evenModel.image F = l.evenModel) ↔ k=l := by
  rw [←model_equiv_iff]
  exact exists_congr fun F => symmetric_erase_image k.model_critical l.model_critical
    k.symmetric l.symmetric F

theorem even_realizes_iff (k : FamilyKey) (hp : EvenCritical P) (h : SymmetricAt P o) :
    k.EvenRealizes P ↔ k.Realizes (insert o P) := by
  unfold EvenRealizes Realizes
  apply exists_congr
  intro F
  have he := symmetric_erase_image (h.completion hp).2 k.model_critical h.insert k.symmetric F
  rwa [erase_insert (h.notMem_of_even hp.even)] at he

theorem EvenRealizes.valid {k : FamilyKey} (h : k.EvenRealizes P) : EvenFamilies P := by
  obtain ⟨F,hF⟩ := h
  have he : (k.evenModel.image F.symm) = P := by rw [←hF,image_affine_symm]
  exact he ▸ k.evenModel_valid.image F.symm

end FamilyKey

theorem even_families_iff_unique :
    EvenFamilies P ↔ ∃! k : FamilyKey, k.EvenRealizes P := by
  constructor
  · intro h
    obtain ⟨hp,o,ho⟩ := h.valid
    obtain ⟨k,hk,hu⟩ := four_families_iff_unique.mp ((evenFamilies_iff hp ho).mp h)
    exact ⟨k,(k.even_realizes_iff hp ho).mpr hk,
      fun l hl => hu _ ((l.even_realizes_iff hp ho).mp hl)⟩
  rintro ⟨k,hk,_⟩
  exact hk.valid

end Directions.Critical
