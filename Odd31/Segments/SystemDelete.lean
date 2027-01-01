/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemPartial

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Deleting an extreme point from a system. Direction counts for centrally symmetric sets. -/

namespace System

variable {P : Finset ℂ} {a o : ℂ} {m : ℕ}

/-- A corner lies on no open segment spanned by other points. -/
def Corner (P : Finset ℂ) (a : ℂ) :=
  ∀ x ∈ P.erase a, ∀ y ∈ P.erase a, a ∉ openSegment ℝ x y

theorem HasSize.corner (h : HasSize (P.erase a) m) (ha : Corner P a) :
    HasSize P m := by
  obtain ⟨S,hs,rfl⟩ := h
  refine ⟨S,⟨?_,hs.compatible,hs.injective⟩,rfl⟩
  intro e he
  obtain ⟨hx,hy,hn,h⟩ := hs.primitive _ he
  refine ⟨erase_subset _ _ hx,erase_subset _ _ hy,hn,?_⟩
  intro z hz
  rcases eq_or_ne z a with rfl|hh
  · exact ha _ hx _ hy
  exact h _ (mem_erase.mpr ⟨hh,hz⟩)

theorem corner_of_sum (hs : ∀ x ∈ P.erase a, a.re+a.im < x.re+x.im) : Corner P a := by
  intro x hx y hy h
  rw [openSegment_eq_image'] at h
  obtain ⟨t,⟨h₁,h₂⟩,ht⟩ := h
  have hr := congrArg Complex.re ht
  have hi := congrArg Complex.im ht
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,Complex.sub_re,
    Complex.sub_im,smul_eq_mul] at hr hi
  linarith [mul_lt_mul_of_pos_left (hs x hx) (sub_pos.mpr h₂),
    mul_lt_mul_of_pos_left (hs y hy) h₁]

theorem codes_erase (ho : o ∈ P) (hs : ∀ x ∈ P, o+o-x ∈ P) (ha : o ≠ a) :
    codes (P.erase a) = codes P := by
  have hh (x : ℂ) (hx : x ∈ P) (h : a ∈ P) (hn : x ≠ a) :
      code (x-a) ∈ codes (P.erase a) := by
    rcases eq_or_ne (o+o-x) a with ht|ht
    · have he : x ≠ o := by rintro rfl;exact ha (by simpa using ht)
      refine mem_codes.mpr ⟨_,mem_erase.mpr ⟨hn,hx⟩,_,mem_erase.mpr ⟨ha,ho⟩,he,?_⟩
      have h₂ : x-a = (2:ℝ) • (x-o) := by rw [←ht,two_smul];abel
      rw [h₂,code_smul _ (by norm_num)]
    have hf : o+o-a ≠ a := by
      intro he
      apply ha
      have he' : o+o = a+a := sub_eq_iff_eq_add.mp he
      simpa only [←two_smul ℝ] using
        (smul_right_injective ℂ (show (2:ℝ) ≠ 0 by norm_num)) (by simpa [two_smul] using he')
    have h₁ : o+o-a ≠ o+o-x := fun he => hn (sub_right_inj.mp he).symm
    refine mem_codes.mpr ⟨_,mem_erase.mpr ⟨hf,hs _ h⟩,_,mem_erase.mpr ⟨ht,hs _ hx⟩,h₁,?_⟩
    congr 1
    abel
  apply Subset.antisymm (codes_mono (erase_subset _ _))
  intro d hd
  obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_codes.mp hd
  rcases eq_or_ne x a with rfl|h₁
  · rw [code_sub_swap]
    exact hh _ hy hx hn.symm
  rcases eq_or_ne y a with rfl|h₂
  · exact hh _ hx hy hn
  exact mem_codes.mpr ⟨_,mem_erase.mpr ⟨h₁,hx⟩,_,mem_erase.mpr ⟨h₂,hy⟩,hn,rfl⟩

end System


end Directions.Critical
