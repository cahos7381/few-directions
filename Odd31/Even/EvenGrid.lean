/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenRows

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace FamilyKey

theorem grid_arm : arm (halves 1 0) = {1} := by simp [arm,halves]

theorem grid_row : row 3 = {spoke 0,spoke 1,spoke 2} := by
  rw [row,show range 3={0,1,2} by decide]
  simp

theorem grid_cases (hx : x ∈ rowModel 3 1 0) :
    x=0 ∨ x=1 ∨ x=spoke 0 ∨ x=spoke 1 ∨ x=spoke 2 ∨
    x= -1 ∨ x= -spoke 0 ∨ x= -spoke 1 ∨ x= -spoke 2 := by
  rw [rowModel,Critical.model,doubled,grid_arm,grid_row] at hx
  simp only [singleton_union,image_insert,image_singleton,mem_insert,mem_union,
    mem_singleton] at hx
  tauto

theorem grid_upper (hx : x ∈ rowModel 3 1 0) : |det (spoke 1) x| ≤ 1 := by
  rcases grid_cases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [det,spoke]

theorem grid_ne : pointOrbit (rowModel 3 1 0) (spoke 0) ≠
    pointOrbit (rowModel 3 1 0) (spoke 1) := by
  intro he
  obtain ⟨F,hF,hx⟩ := pointOrbit_eq.mp he
  have hb : Balanced (rowModel 3 1 0) 0 := symmetric_model _ _
  have h := match_of_balanced hb hb hF
  have hc := row_extrema (show 2≤3 by decide) (show 1+0≤1 by decide)
  have hs := (h.extrema hc hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num at hs
  have hz : spoke 2 ∈ rowModel 3 1 0 := by
    simpa using rows_member 1 0 (show 2<3 by decide)
  have hg := grid_upper (h.mem hz)
  rw [←hx,h.det_eq,abs_mul,hs] at hg
  norm_num [det,spoke] at hg

theorem grid_axis : pointOrbit (rowModel 3 1 0) 1 =
    pointOrbit (rowModel 3 1 0) (spoke 1) := by
  let F := changeAxes 1 0 1 (-1) 0 0 (by norm_num)
  have h₀ : F 0=0 := by apply Complex.ext <;> simp [F]
  have h₁ : F 1=spoke 1 := by apply Complex.ext <;> simp [F,spoke]
  have h₂ : F (spoke 0)= -spoke 0 := by apply Complex.ext <;> simp [F,spoke]
  have h₃ : F (spoke 1)=1 := by apply Complex.ext <;> simp [F,spoke]
  have h₄ : F (spoke 2)=spoke 2 := by apply Complex.ext <;> norm_num [F,spoke]
  apply pointOrbit_eq.mpr
  refine ⟨F,?_,h₁⟩
  rw [rowModel,Critical.model,doubled_image h₀,grid_arm,grid_row]
  simp only [doubled,singleton_union,image_insert,image_singleton,h₁,h₂,h₃,h₄,neg_neg]
  ext z
  simp only [mem_insert,mem_union,mem_singleton]
  tauto

theorem grid_marks : MarkList (rowModel 3 1 0) (insert 0 (row 2)) := by
  apply mark_doubled
  · exact fun _ hx => mem_union_right _ (image_mono _ (range_mono (show 2≤3 by decide)) hx)
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · rw [grid_arm,mem_singleton] at hx
      exact ⟨spoke 1,mem_image.mpr ⟨1,mem_range.mpr (by decide),by simp⟩,hx.symm ▸ grid_axis⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact rowLeader 1 0 (mem_range.mp hi)
  intro F h x hx y hy he
  have eq := pointOrbit_eq.mpr ⟨F,h.image,he⟩
  have hu : row 2 = {spoke 0,spoke 1} := by
    rw [row,show range 2={0,1} by decide]
    simp
  rw [hu,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · rfl
  · exact (grid_ne eq).elim
  · exact (grid_ne eq.symm).elim
  rfl

theorem grid_orbits : orbitCount (rowModel 3 1 0) = 3 := by
  have hz : (0:ℂ) ∉ row 2 := fun h => (positive_row _ _ h).false
  rw [grid_marks.count,card_insert_of_notMem hz,row_card]

end FamilyKey

end Directions.Critical
