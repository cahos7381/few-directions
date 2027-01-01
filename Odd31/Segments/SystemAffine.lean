/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemBasic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Affine invariance of complete systems. -/

namespace System

variable {P Q : Finset ℂ} {x y z w : ℂ} {e f : Edge} {S : Finset Edge}

def transport (F : PlaneMap) (e : Edge) : Edge := (F e.1,F e.2)

theorem along (F : PlaneMap) (x y : ℂ) (t : ℝ) :
    F (x+t • (y-x)) = F x + t • (F y-F x) := by
  rw [affine_linear F (x+_),map_add,map_smul,affine_sub F,affine_linear F x]
  abel

theorem color_iff (F : PlaneMap) (hx : e.1 ≠ e.2) (hy : f.1 ≠ f.2) :
    color (transport F e) = color (transport F f) ↔ color e = color f := by
  have hx' := sub_ne_zero.mpr hx.symm
  have hy' := sub_ne_zero.mpr hy.symm
  have hx'' := sub_ne_zero.mpr (F.injective.ne hx.symm)
  have hy'' := sub_ne_zero.mpr (F.injective.ne hy.symm)
  simp only [color,transport]
  rw [code_eq_iff hx'' hy'',code_eq_iff hx' hy']
  simp only [affine_sub F,← map_smul,F.linear.injective.eq_iff]

theorem turn_zero (F : PlaneMap) (hxy : x ≠ y) (h : turn x y z = 0) :
    turn (F x) (F y) (F z) = 0 := by
  rcases eq_or_ne x z with rfl|hxz
  · simp [turn,det]
  have hh := (code_eq_iff_det (sub_ne_zero.mpr hxy.symm) (sub_ne_zero.mpr hxz.symm)).mpr h
  apply (code_eq_iff_det (sub_ne_zero.mpr (F.injective.ne hxy.symm))
    (sub_ne_zero.mpr (F.injective.ne hxz.symm))).mp
  exact (color_iff (e:=(x,y)) (f:=(x,z)) F hxy hxz).mpr hh

theorem Primitive.image (h : Primitive P e) (F : PlaneMap) :
    Primitive (P.image F) (transport F e) := by
  refine ⟨mem_image_of_mem F h.1,mem_image_of_mem F h.2.1,F.injective.ne h.2.2.1,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [openSegment_eq_image']
  rintro ⟨t,ht,he⟩
  apply h.2.2.2 y hy
  rw [openSegment_eq_image']
  exact ⟨t,ht,F.injective ((along F ..).trans he)⟩

theorem Meets.image (h : Meets e f) (F : PlaneMap) (he : e.1 ≠ e.2) :
    Meets (transport F e) (transport F f) := by
  obtain ⟨z,hz,hh⟩ := h
  refine ⟨F z,?_,turn_zero F he hh⟩
  rw [segment_eq_image'] at hz ⊢
  obtain ⟨t,ht,rfl⟩ := hz
  exact ⟨t,ht,(along F ..).symm⟩

theorem Valid.image (h : Valid P S) (F : PlaneMap) :
    Valid (P.image F) (S.image (transport F)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact (h.primitive _ ha).image F
  · intro e he f hf
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
    rcases h.compatible _ ha _ hb with t|t
    · exact Or.inl (t.image F (h.primitive _ ha).2.2.1)
    exact Or.inr (t.image F (h.primitive _ hb).2.2.1)
  · intro e he f hf hh
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
    apply congrArg (transport F)
    exact h.injective ha hb ((color_iff F (h.primitive _ ha).2.2.1
      (h.primitive _ hb).2.2.1).mp hh)
  intro c hc
  obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_codes.mp hc
  obtain ⟨x,hx₀,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy₀,rfl⟩ := mem_image.mp hy
  have hn' := F.injective.ne_iff.mp hn
  obtain ⟨a,ha,hh⟩ := h.complete _ (mem_codes.mpr ⟨_,hx₀,_,hy₀,hn',rfl⟩)
  exact ⟨_,mem_image_of_mem (transport F) ha,
    (color_iff (f:=(y,x)) F (h.primitive _ ha).2.2.1 hn'.symm).mpr hh⟩

end System

variable {P : Finset ℂ}

theorem HasCompleteSystem.image (h : HasCompleteSystem P) (F : PlaneMap) :
    HasCompleteSystem (P.image F) := by
  obtain ⟨S,hs⟩ := h
  exact ⟨_,hs.image F⟩

theorem hasCompleteSystem_image_iff (F : PlaneMap) :
    HasCompleteSystem (P.image F) ↔ HasCompleteSystem P := by
  refine ⟨fun h => ?_,fun h => h.image F⟩
  have hh := h.image F.symm
  rwa [image_image,show (F.symm ∘ F)=id from funext F.symm_apply_apply,image_id] at hh

end Directions.Critical
