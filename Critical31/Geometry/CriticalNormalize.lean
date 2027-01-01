/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalRadii

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Shearing and rescaling so the first upper ray contains the imaginary unit. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

theorem Largest.rescale (h : Largest P o v) (ht : 0 < t) :
    Largest P o (t • v) := by
  constructor
  · rw [rayPts_pos_smul _ _ _ ht]
    exact h.large
  intro w
  rw [rayPts_pos_smul _ _ _ ht]
  exact h.max w

def shear (t : ℝ) (hx : 0 < x) : PlaneMap :=
  changeAxes (1/x) (-t/x) 0 (1/x) 0 0 (by simp [hx.ne'])

theorem shear_zero (t : ℝ) (hx : 0 < x) : shear t hx 0 = 0 := by
  apply Complex.ext <;> simp [shear]

theorem shear_linear (t : ℝ) (hx : 0 < x) :
    (shear t hx).linear 1 = (1/x) • (1:ℂ) := by
  rw [←sub_zero (1:ℂ),←affine_sub,shear_zero]
  apply Complex.ext <;> simp [shear]

theorem shear_unit (t : ℝ) (hx : 0 < x) : shear t hx (x • spoke t) = I := by
  apply Complex.ext <;> simp [shear,spoke] <;> field_simp
  ring

theorem shear_sorted (hx : 0 < x) (h : (shear t hx z).im ≠ 0) : z.im ≠ 0 ∧ angle (shear t hx z) = angle z - t := by
  have hz : z.im ≠ 0 := by
    intro he
    exact h (by simp [shear,he])
  refine ⟨hz,?_⟩
  simp [angle,shear]
  field_simp
  ring

theorem second_frame (h : Critical P) (ho : Balanced P 0) (hm : Largest P 0 1) :
    ∃ F : PlaneMap, F 0 = 0 ∧ Normalized (P.image F) := by
  let t := (spokes P).min' (spokes_exist h ho)
  have ht : t ∈ spokes P := min'_mem _ _
  obtain ⟨x,hx⟩ := upper_exists ho ht
  have hx' := radii_pos (spoke_ne _) hx
  let F := shear t hx'
  have he := shear_zero t hx'
  refine ⟨F,he,h.affine_critical F,?_,?_,?_,?_⟩
  · exact he ▸ ho.image F
  · have hl := hm.image F
    rw [he,shear_linear] at hl
    have hg := hl.rescale hx'
    rw [smul_smul,mul_one_div_cancel hx'.ne',one_smul] at hg
    exact hg
  · exact mem_image.mpr ⟨_,radii_mem (spoke_ne _) hx,shear_unit t hx'⟩
  intro s hs
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  obtain ⟨hy',ha⟩ := shear_sorted hx' hz'
  rw [ha]
  exact sub_nonneg.mpr (min'_le _ _ (mem_spokes hy hy'))

theorem normalize (h : Critical P) (ho : Balanced P o) (v : ℂ)
    (hv : 10000 ≤ (rayPts P o v).card) :
    ∃ F : PlaneMap, F o = 0 ∧ Normalized (P.image F) := by
  obtain ⟨F,hf,hm⟩ := first_frame hv
  obtain ⟨G,hg,hh⟩ := second_frame (h.affine_critical F) (hf ▸ ho.image F) hm
  refine ⟨F.trans G,by rw [AffineEquiv.trans_apply,hf,hg],?_⟩
  rw [image_image] at hh
  exact hh

end Directions.Critical
