/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.RealTower.TowerAngles

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A variable horizontal row and one off-row point. -/

namespace Boundary

namespace Tower

namespace Uniform

open Complex

variable {A : Finset ℝ} {n r : ℕ} {z : ℂ}

def row (a : ℕ) : ℂ := I - (a:ℂ)

@[simp] theorem row_im (a : ℕ) : (row a).im = 1 := by simp [row]

@[simp] theorem row_re (a : ℕ) : (row a).re = -(a:ℝ) := by simp [row]

theorem row_inj : Function.Injective row := by
  intro a b h
  simpa using congrArg re h

def board (A : Finset ℝ) (r : ℕ) :=
  insert (apex 2) (A.image ofReal ∪ (range (r-1)).image row)

theorem mem_board : z ∈ board A r ↔ z=apex 2 ∨
    (∃ x∈A, (x:ℂ)=z) ∨ ∃ a<r-1, row a=z := by
  simp only [board,mem_insert,mem_union,mem_image,mem_range]

theorem board_card (A : Finset ℝ) (hr : 3 ≤ r) : (board A r).card = A.card + r := by
  have hd : Disjoint (A.image ofReal) ((range (r-1)).image row) := by
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    obtain ⟨a,_,he⟩ := mem_image.mp hw
    have hu := congrArg im he
    simp at hu
  have he : apex 2 ∉ A.image ofReal ∪ (range (r-1)).image row := by
    intro hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨x,_,hx⟩ := mem_image.mp h
      have hu := congrArg im hx
      norm_num at hu
    obtain ⟨a,_,ha⟩ := mem_image.mp h
    have hu := congrArg im ha
    norm_num at hu
  rw [board,card_insert_of_notMem he,card_union_of_disjoint hd,
    card_image_of_injective _ ofReal_injective,card_image_of_injective _ row_inj,card_range]
  omega

theorem board_section (A : Finset ℝ) (r : ℕ) :
    (sectionLine (board A r) 0 1).card = A.card := by
  have he : sectionLine (board A r) 0 1 = A.image ofReal := by
    ext z
    rw [mem_section,mem_board,mem_image]
    constructor
    · rintro ⟨(rfl|h|⟨a,_,rfl⟩),hz⟩
      · norm_num [det] at hz
      · exact h
      simp [det] at hz
    rintro ⟨x,hx,rfl⟩
    exact ⟨Or.inr (Or.inl ⟨x,hx,rfl⟩),by simp [det]⟩
  rw [he,card_image_of_injective _ ofReal_injective]

theorem plane_subset (A : Finset ℝ) (hr : 3 ≤ r) : plane 2 A ⊆ board A r := by
  intro z hz
  rw [mem_board]
  rcases mem_plane.mp hz with rfl|rfl|rfl|h
  · exact Or.inr (Or.inr ⟨0,by omega,by simp [row]⟩)
  · exact Or.inr (Or.inr ⟨1,by omega,by simp [row]⟩)
  · exact Or.inl rfl
  exact Or.inr (Or.inl h)

theorem board_not_pattern (A : Finset ℝ) (hr : 3 ≤ r) : ¬Pattern (board A r) 0 1 := by
  rintro ⟨F,hF,h⟩
  apply no_pattern (q:=2) (by norm_num) A
  have hs : (plane 2 A).image F ⊆ (board A r).image F :=
    image_subset_image (plane_subset A hr)
  refine ⟨F,hF,?_⟩
  rcases h with h|h
  · exact Or.inl (fun z hz => h z (hs hz))
  exact Or.inr (fun z hz => h z (hs hz))

theorem board_noncollinear (hr : 3 ≤ r) (h₀ : (0:ℝ)∈A) (h₁ : (1:ℝ)∈A) :
    ¬Collinear ℝ (board A r : Set ℂ) := by
  intro hc
  exact noncollinear 2 h₀ h₁ (hc.subset (show (plane 2 A : Set ℂ) ⊆ (board A r : Set ℂ)
    from fun _ hz => plane_subset A hr hz))

end Uniform

end Tower

end Boundary

end Directions.Critical
