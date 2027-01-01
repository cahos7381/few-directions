/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Index.FamilyUnique
public import Critical31.Geometry.CriticalEllipse

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {x y z u v : ℂ} {F G : PlaneMap}
  {A B A' B' : Finset ℝ} {a b q t : ℝ} {m n r s i j l : ℕ}

namespace FamilyKey

theorem polygon_realizes (h : PolygonWithCenter P) (he : P.card=2*s+1) (hs : 2≤s) :
    (polygon s hs).Realizes P := by
  obtain ⟨_,_,F,hF⟩ := h
  rw [he,Nat.add_sub_cancel] at hF
  exact ⟨F,hF⟩

theorem ellipse_small (h : ∀ p ∈ P, ellipse 1 1 (-I) p = 1) : General ((doubled P).erase 0) := by
  apply ellipse_general (a:=1) (b:=1) (u:=1) (v:= -I) (by norm_num) (by norm_num)
    (by norm_num [det])
  intro z hz
  obtain ⟨hn,hz⟩ := mem_erase.mp hz
  rcases core_sign hz hn with hh|hh
  · exact h _ hh
  have he : ellipse 1 1 (-I) (-z) = ellipse 1 1 (-I) z := by
    simp only [ellipse,det_neg_right]
    ring
  rw [←he]
  exact h _ hh

theorem unit_square : (polygon 2 (by decide)).Realizes (axesModel {1} {1}) := by
  have hc := pencil_critical based_unit.pos ⟨1,based_unit.one⟩
  apply polygon_realizes
  · apply hc.polygon_of_erase (symmetric_model _ _)
    apply ellipse_small
    intro z hz
    simp [arm,shaft] at hz
    rcases hz with rfl|rfl <;> norm_num [ellipse,det]
  rw [axes_card based_unit.pos based_unit.pos,card_singleton]

theorem small_rows_polygon (hm : m+n ≤ 1) (hn : n=0) :
    (polygon (2+m) (by omega)).Realizes (rowModel 2 m n) := by
  apply polygon_realizes
  · apply (row_critical (show 2 ≤ 2 by decide) m n).polygon_of_erase (symmetric_model _ _)
    apply ellipse_small
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      have he : x=1 := by
        rcases (show m=0 ∨ m=1 by omega) with he|he <;> simp [halves,hn,he] at hx
        exact hx
      norm_num [he,ellipse,det]
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [mem_range] at hi
    interval_cases i <;> norm_num [ellipse,det,spoke]
  rw [rows_card]
  omega

theorem empty_square : (polygon 2 (by decide)).Realizes (rowModel 2 0 0) :=
  small_rows_polygon (by decide) rfl

theorem unit_hexagon : (polygon 3 (by decide)).Realizes (rowModel 2 1 0) :=
  small_rows_polygon (by decide) rfl

theorem half_to_three :
    (rows 3 0 0 (by decide) (by decide)).Realizes (rowModel 2 0 1) := by
  let F := changeAxes 2 0 2 (-1) 0 0 (by norm_num)
  have hF : F 0 = 0 := by apply Complex.ext <;> simp [F]
  have h₁ : F ((1/2:ℝ) • (1:ℂ)) = spoke 1 := by
    apply Complex.ext <;> norm_num [F,spoke]
  have h₂ : F (spoke 0) = -spoke 0 := by apply Complex.ext <;> norm_num [F,spoke]
  have h₃ : F (spoke 1) = spoke 2 := by apply Complex.ext <;> norm_num [F,spoke]
  have hu (i : ℕ) (hi : i < 3) : spoke (i:ℝ) ∈ rowModel 3 0 0 := rows_member _ _ hi
  refine ⟨F,?_⟩
  change (rowModel 2 0 1).image F = rowModel 3 0 0
  apply eq_of_subset_of_card_le
  · rw [rowModel,Critical.model,doubled_image hF]
    have hsub (z : ℂ) (hz : z ∈ (arm (halves 0 1) ∪ row 2).image F) :
        z ∈ rowModel 3 0 0 := by
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      rcases mem_union.mp hw with hz|hz
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
        have hh : a=1/2 := by simpa [halves] using ha
        rw [hh,h₁]
        simpa using hu 1 (by decide)
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      rw [mem_range] at hi
      interval_cases i
      · rw [Nat.cast_zero,h₂]
        apply neg_doubled
        simpa [rowModel,Critical.model] using hu 0 (by decide)
      rw [Nat.cast_one,h₃]
      simpa using hu 2 (by decide)
    intro z hz
    by_cases hn : z=0
    · rw [hn]
      exact origin_model _ _
    rcases core_sign hz hn with hh|hh
    · exact hsub _ hh
    have hs := neg_doubled (hsub _ hh)
    rw [neg_neg] at hs
    exact hs
  rw [card_image_of_injective _ F.injective,rows_card,rows_card]

end FamilyKey

end Directions.Critical
