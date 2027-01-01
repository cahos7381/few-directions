/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalNormalize

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Counting nonhorizontal directions and computing the relevant chord coordinates. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

def angles (P : Finset ℂ) : Finset ℝ :=
  (P.offDiag.filter fun zw => zw.1.im ≠ zw.2.im).image fun zw => angle (zw.1-zw.2)

theorem mem_angles : t ∈ angles P ↔
    ∃ z ∈ P, ∃ w ∈ P, z.im ≠ w.im ∧ angle (z-w) = t := by
  constructor
  · intro ht
    obtain ⟨⟨z,w⟩,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨hzw,hn⟩ := mem_filter.mp hz
    obtain ⟨hz,hw,_⟩ := mem_offDiag.mp hzw
    exact ⟨z,hz,w,hw,hn,rfl⟩
  rintro ⟨z,hz,w,hw,hn,rfl⟩
  exact mem_image.mpr ⟨(z,w),mem_filter.mpr ⟨mem_offDiag.mpr ⟨hz,hw,
    ne_of_apply_ne Complex.im hn⟩,hn⟩,rfl⟩

theorem spoke_code (hn : z.im ≠ 0) : code (spoke (angle z)) = code z := by
  calc
    _ = code (z.im • spoke (angle z)) := (code_smul _ hn).symm
    _ = _ := by rw [spoke_angle hn]

theorem slope_codes (P : Finset ℂ) : (angles P).image (fun t => code (spoke t)) ⊆ codes P := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  obtain ⟨z,hz,w,hw,hn,rfl⟩ := mem_angles.mp ht
  rw [spoke_code (by rw [sub_im]; exact sub_ne_zero.mpr hn)]
  exact code_sub_mem hz hw (ne_of_apply_ne Complex.im hn)

theorem angles_upper (P : Finset ℂ) : (lines P).card ≤ (angles P).card + 1 := by
  have hs : codes P ⊆ insert (code 1) ((angles P).image (fun t => code (spoke t))) := by
    intro x hx
    obtain ⟨z,hz,w,hw,hn,rfl⟩ := mem_codes.mp hx
    rw [mem_insert]
    by_cases he : z.im = w.im
    · left
      rw [code_eq_iff_det (sub_ne_zero.mpr hn) one_ne_zero]
      simp [det,he]
    right
    exact mem_image.mpr ⟨_,mem_angles.mpr ⟨z,hz,w,hw,he,rfl⟩,
      spoke_code (by rw [sub_im];exact sub_ne_zero.mpr he)⟩
  rw [card_lines]
  exact (card_le_card hs).trans ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le _))

theorem angles_exact (hh : code 1 ∈ codes P) : (angles P).card + 1 = (lines P).card := by
  apply le_antisymm _ (angles_upper P)
  have hs := card_le_card (insert_subset hh (slope_codes P))
  have hn : code 1 ∉ (angles P).image (fun t => code (spoke t)) := by
    intro hx
    obtain ⟨t,_,he⟩ := mem_image.mp hx
    rw [code_eq_iff_det (spoke_ne _) one_ne_zero] at he
    simp [det,spoke] at he
  have hf : Function.Injective (fun t => code (spoke t)) := by
    intro x y h
    have he := (code_eq_iff_det (spoke_ne _) (spoke_ne _)).mp h
    simpa [det,spoke,sub_eq_zero] using he
  rw [card_insert_of_notMem hn,card_image_of_injective _ hf] at hs
  rw [card_lines]
  exact hs

theorem Normalized.horizontal (h : Normalized P) : code 1 ∈ codes P := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (radii P 1).card by
    rw [radii_card P one_ne_zero]; have := h.max.large;omega)
  have hp := radii_pos one_ne_zero hx
  have hz := code_sub_mem (radii_mem one_ne_zero hx) h.bal.mem
    (smul_ne_zero hp.ne' one_ne_zero)
  rwa [sub_zero,code_smul _ hp.ne'] at hz

theorem spokes_subset (ho : 0 ∈ P) : spokes P ⊆ angles P := by
  intro t ht
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  obtain ⟨hz,hh⟩ := mem_filter.mp hz
  exact mem_angles.mpr ⟨z,hz,0,ho,hh,by rw [sub_zero]⟩

theorem chord_axis (hz : x • (1:ℂ) ∈ P) (hw : y • spoke t ∈ P) (hy : y ≠ 0) :
    t - x/y ∈ angles P := by
  refine mem_angles.mpr ⟨_,hw,_,hz,by simp [spoke,hy],?_⟩
  simp [angle,spoke]
  field_simp

theorem chord_pair (hu : x • spoke a ∈ P) (hv : y • -spoke b ∈ P)
    (hx : 0 < x) (hy : 0 < y) : mix a x b y ∈ angles P := by
  refine mem_angles.mpr ⟨_,hu,_,hv,?_,?_⟩
  · simp [spoke]
    linarith
  simp [angle,spoke,mix]
  ring

end Directions.Critical
