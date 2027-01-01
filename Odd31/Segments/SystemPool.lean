/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemAffine
public import Odd31.Segments.SystemContact
public import Critical31.Geometry.CriticalFamilies

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Choosing one primitive representative per direction from compatible families. -/

namespace System

variable {P : Finset ℂ} {x y z u v c : ℂ} {B : Edge → Prop} {e f : Edge}

def Represents (P : Finset ℂ) (B : Edge → Prop) (c : ℂ) : Prop :=
  ∃ e, Primitive P e ∧ B e ∧ color e = c

theorem of_pool (hc : ∀ c ∈ codes P, Represents P B c)
    (hb : ∀ e, B e → ∀ f, B f → Compatible e f) : HasCompleteSystem P := by
  have hw (c : codes P) : ∃ e, Primitive P e ∧ B e ∧ color e = c.val := hc _ c.property
  choose g hg using hw
  refine ⟨(codes P).attach.image g,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact (hg i).1
  · intro e he f hf
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    exact hb _ (hg i).2.1 _ (hg j).2.1
  · intro e he f hf hh
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    exact congrArg g (Subtype.ext (((hg i).2.2.symm.trans hh).trans (hg j).2.2))
  intro c hm
  let i : codes P := ⟨c,hm⟩
  exact ⟨_,mem_image_of_mem g (mem_attach _ i),(hg i).2.2⟩

theorem of_special (he : Primitive P e)
    (hc : ∀ c ∈ codes P, c ≠ color e → Represents P B c)
    (hx : ∀ f, B f → Compatible e f)
    (hb : ∀ a, B a → ∀ b, B b → Compatible a b) : HasCompleteSystem P := by
  apply of_pool (B:=fun f => f=e ∨ B f)
  · intro c h
    rcases eq_or_ne c (color e) with rfl|h'
    · exact ⟨_,he,Or.inl rfl,rfl⟩
    obtain ⟨a,ha,hb,hh⟩ := hc c h h'
    exact ⟨_,ha,Or.inr hb,hh⟩
  rintro a (rfl|ha) b (rfl|hb')
  · exact Compatible.refl _
  · exact hx _ hb'
  · exact (hx _ ha).symm
  exact hb _ ha _ hb'

theorem of_angles (he : Primitive P e) (hd : color e = code 1)
    (hc : ∀ t ∈ angles P, Represents P B (code (spoke t)))
    (hx : ∀ f, B f → Compatible e f)
    (hb : ∀ a, B a → ∀ b, B b → Compatible a b) : HasCompleteSystem P := by
  apply of_special he _ hx hb
  intro c h hn
  obtain ⟨a,ha,b,hb',he',rfl⟩ := mem_codes.mp h
  have hv : a.im ≠ b.im := by
    intro hh
    apply hn
    rw [hd,code_eq_iff_det (sub_ne_zero.mpr he') one_ne_zero]
    simp [det,hh]
  rw [←spoke_code (show (a-b).im ≠ 0 by rw [Complex.sub_im];exact sub_ne_zero.mpr hv)]
  exact hc _ (mem_angles.mpr ⟨_,ha,_,hb',hv,rfl⟩)

theorem Compatible.first (h : e.1 = f.1) : Compatible e f := by
  refine Or.inl ⟨_,left_mem_segment ..,?_⟩
  rw [←h]
  simp [turn,det]

theorem Compatible.second (h : e.2 = f.2) : Compatible e f := by
  refine Or.inl ⟨_,right_mem_segment ..,?_⟩
  rw [←h]
  simp [turn]

/-- A primitive segment from the prescribed endpoint on the same line. -/
theorem shorten (hx : x ∈ P) (hy : y ∈ P) (hn : x ≠ y) :
    ∃ z, Primitive P (x,z) ∧ color (x,z) = color (x,y) := by
  let S := P.filter fun z => x ≠ z ∧ color (x,z) = color (x,y)
  have hS : y ∈ S := mem_filter.mpr ⟨hy,hn,rfl⟩
  obtain ⟨z,hz,hs⟩ := exists_min_image S (fun w => ‖w-x‖) ⟨_,hS⟩
  obtain ⟨hz,hz',hc⟩ := mem_filter.mp hz
  refine ⟨_,⟨hx,hz,hz',?_⟩,hc⟩
  intro u hu
  change u ∉ openSegment ℝ x z
  rw [openSegment_eq_image']
  rintro ⟨t,⟨ht,ht'⟩,rfl⟩
  have he : x+t • (z-x)-x = t • (z-x) := add_sub_cancel_left ..
  have hh : x ≠ x+t • (z-x) := by
    apply Ne.symm
    rw [← sub_ne_zero,he]
    exact smul_ne_zero ht.ne' (sub_ne_zero.mpr hz'.symm)
  have hc' : color (x,x+t • (z-x)) = color (x,z) := by
    change code (x+t • (z-x)-x) = code (z-x)
    rw [he,code_smul _ ht.ne']
  have hle := hs _ (mem_filter.mpr ⟨hu,hh,hc'.trans hc⟩)
  rw [he,norm_smul,Real.norm_of_nonneg ht.le] at hle
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hz'.symm)) ht').not_ge hle

theorem horizontal (hn : x ≠ y) (he : x.im=y.im) : color (x,y) = code 1 := by
  change code (y-x) = _
  rw [code_eq_iff_det (sub_ne_zero.mpr hn.symm) one_ne_zero]
  simp [det,he]

theorem horizontal_line (h : Primitive P (x,y)) (he : color (x,y) = code 1) : y.im = x.im := by
  change code (y-x) = code 1 at he
  rw [code_eq_iff_det (sub_ne_zero.mpr h.2.2.1.symm) one_ne_zero] at he
  symm
  simpa [det,sub_eq_zero] using he

theorem meets_horizontal {r : ℝ} (hx : x.im=r) (hy : y.im=r) (hu : u.im ≤ r)
    (hv : r ≤ v.im) : Meets (x,y) (u,v) := by
  rw [meets_iff]
  simp only [turn,det,Complex.sub_re,Complex.sub_im,hx,hy,sub_self,zero_mul,sub_zero]
  rw [mul_mul_mul_comm]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _)
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sub_nonneg.mpr hv))

theorem meets_horizontal' {r : ℝ} (hx : x.im=r) (hy : y.im=r) (hu : r ≤ u.im)
    (hv : v.im ≤ r) : Meets (x,y) (u,v) := by
  rw [meets_iff,mul_comm]
  exact meets_iff.mp (meets_horizontal hx hy hv hu)

theorem meets_vertical {r : ℝ} (hx : x.re=r) (hy : y.re=r) (hu : u.re ≤ r)
    (hv : r ≤ v.re) : Meets (x,y) (u,v) := by
  rw [meets_iff]
  simp only [turn,det,Complex.sub_re,Complex.sub_im,hx,hy,sub_self,zero_mul,zero_sub,
    neg_mul_neg]
  rw [mul_mul_mul_comm]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _)
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sub_nonneg.mpr hv))

end System


end Directions.Critical
