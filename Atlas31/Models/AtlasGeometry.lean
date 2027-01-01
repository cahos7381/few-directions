/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Models.AtlasVector
public import Critical31.Spokes.CentrexDet

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Witnesses that exclude the four families from a symmetric board. -/

namespace Atlas

open Complex

variable {P Q : Finset ℂ} {F : PlaneMap} {x y z w : ℂ} {D : Finset ℂ}
  {A B : Finset ℝ} {d : ℕ} {p q u v : V} {W : List (List V)} {R S : List V}

/-- Reflection identifies opposite open rays. -/
theorem balanced_doubled (P : Finset ℂ) : Balanced (doubled P) 0 := by
  refine ⟨mem_insert_self ..,fun v _ => ?_⟩
  rw [←card_image_of_injective _ neg_injective]
  apply congrArg Finset.card
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨hz,a,ha,he⟩ := mem_rayPts.mp hz
    exact mem_rayPts.mpr ⟨neg_doubled hz,a,ha,by simp [he]⟩
  intro hx
  obtain ⟨hx,a,ha,he⟩ := mem_rayPts.mp hx
  exact mem_image.mpr ⟨-x,mem_rayPts.mpr ⟨neg_doubled hx,a,ha,by simp [he]⟩,neg_neg x⟩

theorem fixed_origin (ho : Balanced P 0) (he : P.image F = doubled Q) : F 0 = 0 :=
  (ho.image F).unique (he.symm ▸ balanced_doubled Q)

theorem origin_inv (hf : F 0 = 0) (x : ℂ) : x = F.symm.linear (F x) := by
  have h := affine_sub F.symm (F x) (F 0)
  rw [AffineEquiv.symm_apply_apply,AffineEquiv.symm_apply_apply,hf,sub_zero,sub_zero] at h
  exact h

theorem det_kernel (hf : F 0 = 0) (hx : (F x).im = 0) (hy : (F y).im = 0) :
    det x y = 0 := by
  have hx' : x = (F x).re • F.symm.linear 1 := by
    rw [← map_smul,show (F x).re • (1:ℂ) = F x by apply Complex.ext <;> simp [hx]]
    exact origin_inv hf x
  have hy' : y = (F y).re • F.symm.linear 1 := by
    rw [← map_smul,show (F y).re • (1:ℂ) = F y by apply Complex.ext <;> simp [hy]]
    exact origin_inv hf y
  rw [hx',hy',det_smul_left,det_smul_right,det_self,mul_zero,mul_zero]

theorem det_kernel' (hf : F 0 = 0) (hx : (F x).re = 0) (hy : (F y).re = 0) :
    det x y = 0 := by
  have hx' : x = (F x).im • F.symm.linear I := by
    rw [← map_smul,show (F x).im • I = F x by apply Complex.ext <;> simp [hx]]
    exact origin_inv hf x
  have hy' : y = (F y).im • F.symm.linear I := by
    rw [← map_smul,show (F y).im • I = F y by apply Complex.ext <;> simp [hy]]
    exact origin_inv hf y
  rw [hx',hy',det_smul_left,det_smul_right,det_self,mul_zero,mul_zero]

/-- A point pair with two distinct nonzero absolute heights in the given projection. -/
def Split (P : Finset ℂ) (x : ℂ) : Prop :=
  ∃ y ∈ P, ∃ z ∈ P, det x y ≠ 0 ∧ det x z ≠ 0 ∧
    det x (y-z) ≠ 0 ∧ det x (y+z) ≠ 0

/-- Generic tests use two independent vectors to leave only four prospective
directions for the middle row of a tricolumnar model. -/
structure Frame (P : Finset ℂ) (x y : ℂ) : Prop where
  fst : x ∈ P
  snd : y ∈ P
  base : det x y ≠ 0
  third : ∃ z ∈ P, det x z ≠ 0 ∧ det y z ≠ 0
  block : Split P x ∧ Split P y ∧ Split P (x-y) ∧ Split P (x+y)

theorem Frame.no_axes (H : Frame P x y) (ho : Balanced P 0)
    (he : P.image F = axesModel A B) : False := by
  have hf : F 0 = 0 := fixed_origin ho he
  have line (w : ℂ) (hw : w ∈ P) : (F w).im = 0 ∨ (F w).re = 0 := by
    have h := mem_image_of_mem F hw
    rw [he,axesModel] at h
    rcases model_cases h with ⟨_,_,h⟩|h|h
    · simp [h]
    · obtain ⟨_,_,hh⟩ := mem_shaft.mp h
      simp [hh]
    obtain ⟨a,_,hh⟩ := mem_shaft.mp h
    have h' := congrArg Complex.re hh
    simp at h'
    exact Or.inr h'
  obtain ⟨z,hz,hxz,hyz⟩ := H.third
  have hxy := H.base
  rcases line _ H.fst with a|a <;> rcases line _ H.snd with b|b <;>
    rcases line _ hz with c|c <;>
    first | exact hxy (det_kernel hf a b) | exact hxy (det_kernel' hf a b)
          | exact hxz (det_kernel hf a c) | exact hxz (det_kernel' hf a c)
          | exact hyz (det_kernel hf b c) | exact hyz (det_kernel' hf b c)

def Height (F : PlaneMap) (x : ℂ) := (F x).im = 0 ∨ (F x).im = 1 ∨ (F x).im = -1

theorem height_cases (hf : F 0 = 0) (hx : Height F x) (hy : Height F y) :
    (F x).im = 0 ∨ (F y).im = 0 ∨ (F (x-y)).im = 0 ∨ (F (x+y)).im = 0 := by
  have hu : F (x-y) = F x - F y := by
    rw [affine_linear F (x-y),hf,add_zero,affine_sub]
  have hv : F (x+y) = F x + F y := by
    simp only [affine_linear F (x+y),affine_linear F x,affine_linear F y,map_add,hf,add_zero]
  rw [hu,hv,sub_im,add_im]
  rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;> norm_num [hx,hy]

theorem Split.ne_height (H : Split P x) (hf : F 0 = 0) (hl : ∀ z ∈ P, Height F z) :
    (F x).im ≠ 0 := by
  obtain ⟨y,hy,z,hz,a,b,c,d⟩ := H
  intro hn
  rcases height_cases hf (hl y hy) (hl z hz) with h|h|h|h
  · exact a (det_kernel hf hn h)
  · exact b (det_kernel hf hn h)
  · exact c (det_kernel hf hn h)
  exact d (det_kernel hf hn h)

theorem Frame.no_rows (H : Frame P x y) (ho : Balanced P 0)
    (ht : Tricolumnar P) : False := by
  obtain ⟨F,r,m,n,_,he⟩ := ht
  have hf : F 0 = 0 := fixed_origin ho he
  have line (w : ℂ) (hw : w ∈ P) : Height F w := by
    have h := mem_image_of_mem F hw
    rw [he,rowModel] at h
    unfold Height
    rcases model_cases h with ⟨_,_,h⟩|h|h
    · simp [h]
    · obtain ⟨_,_,hh⟩ := mem_image.mp h
      simp [← hh,spoke]
    obtain ⟨_,_,hh⟩ := mem_image.mp h
    have h' := congrArg Complex.im hh
    simp [spoke] at h'
    exact Or.inr (Or.inr (by linarith))
  obtain ⟨a,b,c,d⟩ := H.block
  rcases height_cases hf (line _ H.fst) (line _ H.snd) with h|h|h|h
  · exact a.ne_height hf line h
  · exact b.ne_height hf line h
  · exact c.ne_height hf line h
  exact d.ne_height hf line h

theorem Frame.exclude (H : Frame P x y) (ho : Balanced P 0)
    (hc : Critical P) (hg : ¬ General (P.erase 0)) : ¬ FourFamilies P := by
  rintro (hl|hp)
  · rcases hl with ⟨_,_,_,_,he⟩|⟨_,_,_,_,_,_,_,he⟩|h
    · exact H.no_axes ho he
    · exact H.no_axes ho he
    exact H.no_rows ho h
  exact hg ((hc.polygon_iff_erase ho).mp hp)

end Atlas


end Directions.Critical
