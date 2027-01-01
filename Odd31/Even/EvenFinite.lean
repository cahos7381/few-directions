/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenParam

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

/-- One of the 117 sporadic models and a point orbit on it. -/
structure SporadicPuncture where
  base : Finset ℂ
  member : base ∈ sporadics
  orbit : Set ℂ
  hit : orbit ∈ base.image (pointOrbit base)

def PuncturedSporadic (P : Finset ℂ) : Prop :=
  ∃ a, Completion P a ∧ ¬ FourFamilies (insert a P)

theorem PuncturedSporadic.not_family (hp : PuncturedSporadic P) : ¬ PuncturedFamily P := by
  obtain ⟨a,ha,hf⟩ := hp
  rintro ⟨b,hb,hg⟩
  have he := completion_unique_all ha (show Completion P b from ⟨hb,hg.critical⟩)
  exact hf (he.symm ▸ hg)

namespace SporadicPuncture

def mark (k : SporadicPuncture) : ℂ := (mem_image.mp k.hit).choose
theorem mark_mem (k : SporadicPuncture) : k.mark ∈ k.base :=
  (mem_image.mp k.hit).choose_spec.1
theorem mark_eq (k : SporadicPuncture) : pointOrbit k.base k.mark = k.orbit :=
  (mem_image.mp k.hit).choose_spec.2

def model (k : SporadicPuncture) := k.base.erase k.mark
def Realizes (k : SporadicPuncture) (P : Finset ℂ) := ∃ F : PlaneMap, P.image F = k.model

theorem realizes_self (k : SporadicPuncture) : k.Realizes k.model :=
  ⟨AffineEquiv.refl ℝ ℂ,image_id⟩

theorem Realizes.valid {k : SporadicPuncture} (h : k.Realizes P) : PuncturedSporadic P := by
  obtain ⟨F,hF⟩ := h
  have he : (insert (F.symm k.mark) P).image F = k.base := by
    rw [image_insert,F.apply_symm_apply,hF,model,insert_erase k.mark_mem]
  have hc := sporadic_iff.mpr ⟨k.base,k.member,F,he⟩
  refine ⟨F.symm k.mark,⟨?_,hc.1⟩,hc.2⟩
  intro hx
  have hh := mem_image_of_mem F hx
  rw [hF,F.apply_symm_apply] at hh
  exact notMem_erase _ _ hh

theorem model_equiv_iff (k l : SporadicPuncture) :
    (∃ F : PlaneMap, k.model.image F = l.model) ↔ k=l := by
  refine ⟨?_,fun he => he ▸ k.realizes_self⟩
  rintro ⟨F,hF⟩
  obtain ⟨he,hz⟩ := (erase_image_iff (sporadics_valid k.member).1
    (sporadics_valid l.member).1 k.mark_mem l.mark_mem F).mp hF
  have hk := sporadics_injective (List.mem_toFinset.mpr k.member)
    (List.mem_toFinset.mpr l.member) (affineClass_eq.mpr ⟨F,he⟩)
  have hor : k.orbit = l.orbit := by
    rw [← k.mark_eq,← l.mark_eq,← hk]
    exact pointOrbit_eq.mpr ⟨F,he.trans hk.symm,hz⟩
  cases k
  cases l
  simp only at hk hor
  congr

theorem Realizes.unique {k l : SporadicPuncture} (h : k.Realizes P) (g : l.Realizes P) :
    k=l := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨G,hG⟩ := g
  apply (model_equiv_iff _ _).mp
  refine ⟨F.symm.trans G,?_⟩
  change k.model.image (G ∘ F.symm) = _
  rw [←image_image,←hF,image_affine_symm,hG]

end SporadicPuncture

theorem punctured_sporadic_iff_unique :
    PuncturedSporadic P ↔ ∃! k : SporadicPuncture, k.Realizes P := by
  refine ⟨?_,fun h => h.exists.elim (fun _ hk => hk.valid)⟩
  rintro ⟨a,ha,hf⟩
  obtain ⟨Q,hQ,F,hF⟩ := sporadic_iff.mp ⟨ha.2,hf⟩
  have hx : F a ∈ Q := hF ▸ mem_image_of_mem F (mem_insert_self a P)
  let k : SporadicPuncture := ⟨Q,hQ,pointOrbit Q (F a),mem_image_of_mem _ hx⟩
  obtain ⟨G,hG,hx'⟩ := pointOrbit_eq.mp k.mark_eq.symm
  have hh : k.Realizes P := by
    refine ⟨F.trans G,?_⟩
    have hh' := (erase_image_iff ha.2 (sporadics_valid k.member).1
      (mem_insert_self a P) k.mark_mem (F.trans G)).mpr
      ⟨by change (insert a P).image (G ∘ F) = _;rw [←image_image,hF];exact hG,hx'⟩
    rw [erase_insert ha.1] at hh'
    exact hh'
  exact ⟨k,hh,fun _ hu => hu.unique hh⟩


end Directions.Critical
