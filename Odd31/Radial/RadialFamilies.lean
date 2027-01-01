/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Radial.RadialMiddle

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Radial

/-! The four infinite families in their reduced coordinates. -/

open FamilyKey Complex

theorem rows {r m n : ℕ} (hr : 2≤r) (hb : 3≤r ∨ 2≤m+n) :
    Separates (rowModel r m n) := by
  have ho : Balanced (rowModel r m n) 0 := FamilyKey.balanced (.rows r m n hr hb)
  by_cases hex : r=3 ∧ m=1 ∧ n=0
  · rcases hex with ⟨rfl,rfl,rfl⟩
    apply marked ho grid_marks
    exact fun _ hx _ hy he => outer_inj hx hy he
  apply marked ho (short_row_marks hr hb hex)
  intro x hx y hy he
  have hn : (r:ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    have hs := he.2
    rw [inner_area,inner_area] at hs
    have h4 := mul_left_cancel₀ hn (mul_left_cancel₀ (by norm_num : (2:ℝ)≠0) hs)
    have h := (pow_left_inj₀ (Pos.halves _ _ _ ha).le (Pos.halves _ _ _ hb).le
      (by decide : 4≠0)).mp h4
    rw [h]
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    rw [mem_range] at hi
    exact (hex (middle_outer hr hb (by omega) ha he)).elim
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    rw [mem_range] at hi
    exact (hex (middle_outer hr hb (by omega) ha he.symm)).elim
  exact outer_inj hx hy he

theorem family (k : FamilyKey) : Separates k.model := by
  cases k with
  | pencil A h₁ h₂ _ => exact axes ⟨h₁,h₂⟩ based_unit
  | cross q m n hq hm hn => exact axes (based_powers hq (by omega)) (based_powers hq (by omega))
  | rows r m n hr hb => exact rows hr hb
  | polygon s hs => exact polygon hs

end Radial

end Directions.Critical
