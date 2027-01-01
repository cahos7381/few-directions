/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalRunExtend

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Changing the horizontal origin and step while preserving all heights. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

def reread (b : ℝ) (hd : d ≠ 0) : PlaneMap :=
  changeAxes (1/d) (-b/d) 0 1 0 0 (by simp [hd])

theorem reread_zero (b : ℝ) (hd : d ≠ 0) : reread b hd 0 = 0 := by
  apply Complex.ext <;> simp [reread]

theorem reread_linear (b : ℝ) (hd : d ≠ 0) (x : ℝ) :
    (reread b hd).linear (spoke x) = spoke ((x-b)/d) := by
  rw [←sub_zero (spoke x),←affine_sub,reread_zero]
  apply Complex.ext <;> simp [reread,spoke]
  field_simp
  ring

theorem reread_angle (b : ℝ) (hd : d ≠ 0) (hz : z.im ≠ 0) :
    angle (reread b hd z) = (angle z - b)/d := by
  simp [reread,angle]
  field_simp
  ring

theorem reread_onto (b : ℝ) (hd : d ≠ 0) (ht : t ∈ spokes (P.image (reread b hd))) :
    ∃ x ∈ spokes P, t = (x-b)/d := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
  have hn : z.im ≠ 0 := by simpa [reread] using hp'
  exact ⟨_,mem_spokes hz hn,reread_angle b hd hn⟩

theorem radii_image (hf : F 0 = 0) (hv : v ≠ 0) (P : Finset ℂ) :
    radii (P.image F) (F.linear v) = radii P v := by
  ext x
  rw [mem_radii (F.linear.map_ne_zero_iff.mpr hv),mem_radii hv,←map_smul,
    ←sub_zero (x • v),←affine_sub,hf,sub_zero]
  simp [F.injective.eq_iff]

theorem UnitPair.reread (h : UnitPair P x) (b : ℝ) (hd : d ≠ 0) :
    UnitPair (P.image (reread b hd)) ((x-b)/d) := by
  unfold UnitPair SingleRay upper lower
  rw [←reread_linear b hd,←map_neg,radii_image (reread_zero b hd) (spoke_ne _),
    radii_image (reread_zero b hd) (neg_ne_zero.mpr (spoke_ne _))]
  exact h

theorem Adjacent.reread_pos (h : Adjacent P x y) (hx : UnitPair P x) (hy : UnitPair P y)
    (b : ℝ) (hd : 0 < d) :
    Adjacent (P.image (reread b hd.ne')) ((x-b)/d) ((y-b)/d) := by
  refine ⟨(hx.reread b hd.ne').1.spoke_mem,(hy.reread b hd.ne').1.spoke_mem,
    (div_lt_div_iff_of_pos_right hd).mpr (sub_lt_sub_right h.lt _),?_⟩
  intro t ht hl
  obtain ⟨s,hs,rfl⟩ := reread_onto b hd.ne' ht
  rw [div_lt_div_iff_of_pos_right hd,sub_lt_sub_iff_right] at hl
  rw [div_le_div_iff_of_pos_right hd,sub_le_sub_iff_right]
  exact h.next _ hs hl

theorem Adjacent.reread_neg (h : Adjacent P x y) (hx : UnitPair P x) (hy : UnitPair P y)
    (b : ℝ) :
    Adjacent (P.image (reread b (by norm_num : (-1:ℝ) ≠ 0))) (b-y) (b-x) := by
  have hn : (-1:ℝ) ≠ 0 := by norm_num
  have hm := hx.reread b hn
  have hk := hy.reread b hn
  simp only [div_neg,div_one,neg_sub] at hm hk
  refine ⟨hk.1.spoke_mem,hm.1.spoke_mem,by linarith [h.lt],?_⟩
  intro t ht hl
  obtain ⟨s,hs,rfl⟩ := reread_onto b hn ht
  rw [div_neg,div_one,neg_sub] at hl ⊢
  by_contra! he
  have := h.next _ hs (by linarith)
  linarith

end Directions.Critical
