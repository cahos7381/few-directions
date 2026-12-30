/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.NearField
/-!
# A finite test for affine equivalence of arbitrary missing subsets
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {p c b : ℂ} {k j l : ℕ}

open Turn Turn.Petals Turn.Wheel Turn.Neck Turn.Shapes
open scoped ComplexConjugate

variable {i : ℕ}

open Turn.Rim Turn.Margin
variable {X Y : Finset ℂ} {U : PlaneMap}

def Coupled (X P Y Q : Finset ℂ) : Prop :=
  ∃ F : PlaneMap, X.image F=Y ∧ P.image F=Q

theorem Coupled.holes (h : Coupled X P Y Q) : Coupled X (X \ P) Y (Y \ Q) := by
  obtain ⟨F,hF,hP⟩ := h
  exact ⟨F,hF,by rw [image_sdiff _ _ F.injective,hF,hP]⟩

theorem Hull.coupled (h : Hull P X) (h' : Hull Q Y) :
    affineClass P=affineClass Q ↔ Coupled X (X \ P) Y (Y \ Q) := by
  rw [affineClass_eq_iff]
  constructor
  · rintro ⟨F,hF⟩
    have hv := h.affine F
    rw [hF] at hv
    exact Coupled.holes ⟨F,hv.unique h',hF⟩
  intro he
  have hh := he.holes
  rw [Finset.sdiff_sdiff_eq_self h.sub,Finset.sdiff_sdiff_eq_self h'.sub] at hh
  obtain ⟨F,_,hF⟩ := hh
  exact ⟨F,hF⟩

theorem one_actions (g : ℂ) (ht : 5≤t) :
    (layers g t 1).image F=layers g t 1 ↔ F∈motions g t 1 := by
  have ht' : 0<t := by omega
  rw [one_stack,motions,mem_union,mem_image,mem_image]
  simp only [Nat.sub_self,pow_zero,mul_one]
  have hu : UnitSet (roots t) := fun _ hx => roots_unit ht' hx
  constructor
  · intro hF
    have hc := (card_roots ht').symm ▸ ht
    have hf : ∀ x∈roots t, ‖F x‖=1 := fun x hx => hu _ (by rw [←hF];exact mem_image_of_mem F hx)
    have h₁ : F 1∈roots t := by rw [←hF];exact mem_image_of_mem _ (one_mem_roots ht')
    rcases Symmetry.orthogonal F (fixed_centre F hc hu hf) hc hu hf with he|he
    · exact .inl ⟨_,h₁,he.symm⟩
    exact .inr ⟨_,h₁,he.symm⟩
  intro he
  apply eq_of_subset_of_card_le _ (card_image_of_injective _ F.injective).ge
  rw [image_subset_iff]
  intro x hx
  rcases he with ⟨w,hw,rfl⟩|⟨w,hw,rfl⟩
  · rw [Symmetry.rotation_apply (unit_ne (hu _ hw))]
    exact mul_mem_roots ht' hw hx
  rw [Symmetry.reflection_apply (unit_ne (hu _ hw)),←Complex.inv_eq_conj (hu _ hx)]
  exact mul_mem_roots ht' hw (inv_mem_roots ht' hx)

theorem stack_actions (ht : 5≤t) (hq : 0<q) (hg : ‖g‖=1) (ha : Aperiodic g) :
    (layers g t q).image F=layers g t q ↔ F∈motions g t q := by
  by_cases h : q=1
  · subst q
    exact one_actions g ht
  have hs : Stack g t q := ⟨hg,ha.distinct (by omega) _,by omega,by omega⟩
  change F∈automorphisms (layers g t q) ↔ _
  rw [hs.actions]
  rfl

/-- The defect sets are compared by one of the 2t dihedral motions.
If the step is reversed, first conjugate the target. -/
def DihedralMatch (g w : ℂ) (t q : ℕ) (X Y : Finset ℂ) : Prop :=
  ((q=1 ∨ g^t=w^t) ∧ ∃ F∈motions g t q, X.image F=Y) ∨
  (g^t=(w^t)⁻¹ ∧ ∃ F∈motions g t q, X.image F=Y.image (Symmetry.reflection 1))

theorem reflected_stack (ht : 5≤t) (hq : 0<q) (hg : ‖g‖=1) (hw : ‖w‖=1)
    (ha : Aperiodic w) (hs : g^t=(w^t)⁻¹) :
    (layers w t q).image (Symmetry.reflection 1)=layers g t q := by
  by_cases he : q=1
  · subst q
    rw [one_stack g t,←one_stack w t]
    exact (one_actions w ht).mpr (mem_union_right _ (mem_image.mpr
      ⟨1,one_mem_roots (by omega),by simp⟩))
  have ho : Stack w t q := ⟨hw,ha.distinct (by omega) _,by omega,by omega⟩
  rw [←shift_reflect ho.model.unit one_ne_zero,shift_one,ho.flip]
  exact layers_congr ho.pos ho.inverse.nonzero (unit_ne hg) (by rw [inv_pow,hs]) _

theorem affine_images (G F : PlaneMap) (P : Finset ℂ) :
    (P.image F).image G=P.image (F.trans G) := image_image

theorem coupled_match (ht : 5≤t) (hq : 0<q) (hg : ‖g‖=1) (hw : ‖w‖=1)
    (ha : Aperiodic g) (ha' : Aperiodic w) :
    Coupled (layers g t q) X (layers w t q) Y ↔ DihedralMatch g w t q X Y := by
  have same (hs : q=1 ∨ g^t=w^t) : layers g t q=layers w t q := by
    rcases hs with hs|hs
    · rw [hs,one_stack,one_stack]
    exact layers_congr (by omega) (unit_ne hg) (unit_ne hw) hs _
  let R := Symmetry.reflection 1
  constructor
  · rintro ⟨F,hF,hXY⟩
    have he : (q=1 ∨ g^t=w^t) ∨ g^t=(w^t)⁻¹ := by
      by_cases h : q=1
      · exact .inl (.inl h)
      have hs : Stack g t q := ⟨hg,ha.distinct (by omega) _,by omega,by omega⟩
      have hs' : Stack w t q := ⟨hw,ha'.distinct (by omega) _,by omega,by omega⟩
      exact ((hs.equiv hs').mp (affineClass_eq_iff.mpr ⟨F,hF⟩)).imp Or.inr id
    rcases he with e|e
    · exact .inl ⟨e,F,(stack_actions ht hq hg ha).mp (hF.trans (same e).symm),hXY⟩
    refine .inr ⟨e,F.trans R,(stack_actions ht hq hg ha).mp ?_,?_⟩
    · exact (affine_images R F _).symm.trans
        ((congrArg (image R) hF).trans (reflected_stack ht hq hg hw ha' e))
    exact (affine_images R F _).symm.trans (congrArg (image R) hXY)
  rintro (⟨e,F,hF,hXY⟩|⟨e,F,hF,hXY⟩)
  · exact ⟨F,((stack_actions ht hq hg ha).mpr hF).trans (same e),hXY⟩
  have hv := ((stack_actions ht hq hg ha).mpr hF).trans (reflected_stack ht hq hg hw ha' e).symm
  refine ⟨F.trans R.symm,?_,?_⟩
  · exact (affine_images R.symm F _).symm.trans
      ((congrArg (image R.symm) hv).trans (image_affine_symm R _))
  exact (affine_images R.symm F _).symm.trans
    ((congrArg (image R.symm) hXY).trans (image_affine_symm R _))

end Directions.BandGap.Lift.Drop
