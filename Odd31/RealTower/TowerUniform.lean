/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.RealTower.TowerDyadic
public import Odd31.RealTower.TowerRows

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Uniform witnesses with any prescribed number of off-line points. -/

namespace Boundary

namespace Tower

namespace Uniform

open Complex

variable {n r a : ℕ} {x : ℝ}

def directions (n r : ℕ) :=
  grid n r ∪ tails n r ∪ ((grid n r).image (2 * ·) \ grid n r)

theorem directions_card (hn : 0 < n) (r : ℕ) :
    (directions n r).card ≤ (grid n r).card + 2 * ((grid n r).card / n) := by
  let X := (grid n r).image (2 * ·) \ grid n r
  calc
    _ ≤ (grid n r ∪ tails n r).card + X.card := card_union_le _ _
    _ ≤ (grid n r).card + (tails n r).card + X.card :=
      Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ (grid n r).card + (grid n r).card / n + (grid n r).card / n :=
      Nat.add_le_add (Nat.add_le_add_left (tails_small hn r) _) (double_small hn r)
    _ = _ := by omega

theorem apex_row (hn : 2 ≤ n) (ha : a < r-1) :
    -angle (row a - apex 2) ∈ directions n r := by
  have he : -angle (row a - apex 2) = (↑(2*a):ℝ) := by
    simp [angle]
    ring
  rw [he]
  exact mem_union_left _ (mem_union_left _ (small_mem hn (by omega)))

theorem apex_base (hx : x ∈ grid n r) :
    -angle (apex 2 - (x:ℂ)) ∈ directions n r := by
  have he : -angle (apex 2 - (x:ℂ)) = 2*x := by
    simp [angle]
    ring
  rw [he]
  by_cases h : 2*x ∈ grid n r
  · exact mem_union_left _ (mem_union_left _ h)
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _ hx,h⟩)

theorem row_base (ha : a < r-1) (hx : x ∈ grid n r) :
    -angle (row a - (x:ℂ)) ∈ directions n r := by
  have he : -angle (row a - (x:ℂ)) = x+a := by simp [angle]
  rw [he]
  exact mem_union_left _ (translated hx (by omega))

theorem board_directions (hn : 2 ≤ n) (r : ℕ) :
    (angles (board (grid n r) r)).image Neg.neg ⊆ directions n r := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  obtain ⟨z,hz,w,hw,hne,rfl⟩ := mem_angles.mp hu
  rcases mem_board.mp hz with rfl|⟨x,hx,rfl⟩|⟨a,ha,rfl⟩ <;>
    rcases mem_board.mp hw with rfl|⟨y,hy,rfl⟩|⟨b,hb,rfl⟩
  · exact (hne rfl).elim
  · exact apex_base hy
  · rw [neg_swap]
    exact apex_row hn hb
  · rw [neg_swap]
    exact apex_base hx
  · exact (hne rfl).elim
  · rw [neg_swap]
    exact row_base hb hx
  · exact apex_row hn ha
  · exact row_base ha hy
  simp at hne

theorem uniform (hn : 2 ≤ n) (hr : 3 ≤ r) :
    ∃ (P : Finset ℂ) (k : ℕ), ¬Collinear ℝ (P : Set ℂ) ∧ (0:ℂ)∈P ∧ (1:ℂ)∈P ∧
      ¬Pattern P 0 1 ∧ (sectionLine P 0 1).card = k ∧ P.card = k+r ∧
      r*n^2 ≤ k ∧ k ≤ r*n^2*2^n ∧
      (lines P).card ≤ k+1+2*(k/n) := by
  have hn' : 0 < n := by omega
  let A := grid n r
  let P := board A r
  have h₀ : (0:ℝ)∈A := by simpa using small_mem (r:=r) (a:=0) hn (by omega)
  have h₁ : (1:ℝ)∈A := by simpa using small_mem (r:=r) (a:=1) hn (by omega)
  have hp₀ : (0:ℂ)∈P := by simpa using plane_subset A hr (horizontal 2 h₀)
  have hp₁ : (1:ℂ)∈P := by simpa using plane_subset A hr (horizontal 2 h₁)
  refine ⟨P,A.card,board_noncollinear hr h₀ h₁,hp₀,hp₁,board_not_pattern A hr,
    board_section A r,board_card A hr,(length_lower n r).trans (grid_lower hn' r),
    grid_upper n r,?_⟩
  have hh : code 1 ∈ codes P := by simpa using code_sub_mem hp₁ hp₀ one_ne_zero
  have hu := (card_le_card (board_directions hn r)).trans (directions_card hn' r)
  rw [card_image_of_injective _ neg_injective] at hu
  rw [←angles_exact hh]
  change (angles P).card ≤ A.card + 2 * (A.card / n) at hu
  omega

end Uniform

end Tower

end Boundary

end Directions.Critical
