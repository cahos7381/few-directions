/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalHalfGrid

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Every tricolumnar model is critical, with both middle chains independently optional. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

theorem row_angles (r m n : ℕ) : angles (rowModel r m n) ⊆ rowSlopes r m n := by
  apply model_angles
  · intro z hz w hw hh
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    exact (hh rfl).elim
  · intro z hz w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    obtain hi := mem_range.mp hi
    obtain hj := mem_range.mp hj
    apply mem_union_left
    refine mem_image.mpr ⟨i+j,mem_range.mpr (by omega),?_⟩
    simp [spoke,angle]
    ring
  intro z hz x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  simpa [spoke,angle] using rowSlopes_axis (mem_range.mp hi) hx

theorem row_critical (hr : 2 ≤ r) (m n : ℕ) : Critical (rowModel r m n) := by
  refine ⟨?_,⟨_,rows_card r m n⟩,?_⟩
  · have h₀ : spoke 0 ∈ row r := mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩
    have h₁ : spoke 1 ∈ row r := mem_image.mpr ⟨1,mem_range.mpr (by omega),by simp⟩
    apply model_noncol (outer_mem _ h₀) (outer_mem _ h₁) (origin_model ..)
    simp [spoke,det]
  have := angles_upper (rowModel r m n)
  have := card_le_card (row_angles r m n)
  have := rowSlopes_card r m n
  rw [rows_card]
  omega

theorem Tricolumnar.critical (h : Tricolumnar P) : Critical P := by
  obtain ⟨_,_,_,_,hr,he⟩ := h
  exact critical_of_image he (row_critical hr _ _)

theorem LinearFamilies.critical (h : LinearFamilies P) : Critical P := by
  rcases h with h|h|h
  · exact h.critical
  · exact h.critical
  exact h.critical

theorem central_iff (ho : Balanced P o) (v : ℂ) (hv : 10000 ≤ (rayPts P o v).card) :
    Critical P ↔ LinearFamilies P :=
  ⟨fun h => h.central_models ho v hv,LinearFamilies.critical⟩

theorem one_row_is_axes (m n : ℕ) : rowModel 1 m n = axesModel (halves m n) {1} := by
  have he : row 1 = shaft {1} := by
    ext z
    simp [row,shaft,show spoke 0 = I from rfl]
  rw [rowModel,axesModel,he]

theorem one_row_pencil (h : 0 < m+n) : Bipencil (rowModel 1 m n) := by
  refine ⟨AffineEquiv.refl ℝ ℂ,halves m n,card_pos.mp (by rw [halves_card];exact h),
    Pos.halves m n,?_⟩
  rw [one_row_is_axes]
  exact image_id

end Directions.Critical
