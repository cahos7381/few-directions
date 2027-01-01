/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.SporadicFields
public import Directions.Coordinates.Mantle27LiteralFrame

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Interpreting the field counts in ordinary point coordinates. -/

open Complex Arithmetic ShortAsym
variable {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

theorem frame_triangle (hn : ¬Collinear ℝ (P : Set ℂ)) :
    ∃ F : PlaneMap, 0 ∈ P.image F ∧ 1 ∈ P.image F ∧ I ∈ P.image F := by
  have hne : P.Nonempty := by
    by_contra h
    apply hn
    rw [not_nonempty_iff_eq_empty.mp h,collinear_iff_exists_forall_eq_smul_vadd]
    exact ⟨0,0,fun z hz => (notMem_empty z hz).elim⟩
  obtain ⟨o,ho⟩ := hne
  have hx : ∃ x ∈ P, x ≠ o := by
    by_contra! h
    apply hn
    apply (collinear_iff_of_mem (show o ∈ (P : Set ℂ) from ho)).mpr
    exact ⟨0,fun z hz => ⟨0,by simpa using h z hz⟩⟩
  obtain ⟨x,hx,hxo⟩ := hx
  have hy : ∃ y ∈ P, det (y-o) (x-o) ≠ 0 := by
    by_contra! h
    apply hn
    apply (collinear_iff_of_mem (show o ∈ (P : Set ℂ) from ho)).mpr
    refine ⟨x-o,?_⟩
    intro z hz
    by_cases he : z=o
    · exact ⟨0,by simp [he]⟩
    have h₁ := sub_ne_zero.mpr he
    have h₂ := sub_ne_zero.mpr hxo
    obtain ⟨r,hr⟩ := (code_eq_iff h₁ h₂).mp ((code_eq_iff_det h₁ h₂).mpr (h z hz))
    exact ⟨r,by change z = r • (x-o)+o; rw [hr,sub_add_cancel]⟩
  obtain ⟨y,hy,hd⟩ := hy
  obtain ⟨F,hF⟩ := Literal.frame_exists o (Literal.independent_iff_det.mpr hd)
  exact ⟨F.symm,mem_image.mpr ⟨o,ho,F.symm_apply_eq.mpr (by simp [hF])⟩,
    mem_image.mpr ⟨y,hy,F.symm_apply_eq.mpr (by simp [hF])⟩,
    mem_image.mpr ⟨x,hx,F.symm_apply_eq.mpr (by simp [hF])⟩⟩

/-- On every noncollinear finite real plane set, allowing an affine change
of coordinates, the fields of slopes and of point coordinates agree. -/
theorem over_iff_coordinates (hn : ¬Collinear ℝ (P : Set ℂ)) :
    Over K P ↔ HasCoordinates K P := by
  refine ⟨fun h => ?_,HasCoordinates.over⟩
  obtain ⟨F,h₀,h₁,hI⟩ := frame_triangle hn
  exact ⟨F,(over_frame h₀ h₁ (Or.inl hI)).mp (h.image F)⟩

theorem sporadic_over_coordinates (K : IntermediateField ℚ ℝ) :
    sporadicClasses (HasCoordinates K) = sporadicClasses (Over K) := by
  ext A
  exact exists_congr fun P => and_congr_right fun h =>
    and_congr_right fun _ => and_congr_left' (over_iff_coordinates h.noncol).symm

theorem sporadic_coordinate_count (K : IntermediateField ℚ ℝ) :
    (sporadicClasses (HasCoordinates K)).ncard =
      75 + (if Real.sqrt 2 ∈ K then 18 else 0) + (if Real.sqrt 3 ∈ K then 2 else 0) +
      (if Real.sqrt 5 ∈ K then 21 else 0) + (if h ∈ K then 1 else 0) := by
  rw [sporadic_over_coordinates,sporadic_field_count]

theorem rational_coordinate_count :
    (sporadicClasses (HasCoordinates (⊥ : IntermediateField ℚ ℝ))).ncard = 75 := by
  rw [sporadic_over_coordinates,sporadic_rational_count]

end Directions.Critical
