module

public import Directions.Occupancy.Basic

/-!
# Distinct distances between different points
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace Directions.Chord

/-- The length of each nondegenerate segment, counted once. -/
def lengths (P : Finset ℂ) : Finset ℝ :=
  P.offDiag.image fun p => ‖p.1 - p.2‖

theorem mem_lengths {P : Finset ℂ} {r : ℝ} :
    r ∈ lengths P ↔ ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ ‖x - y‖ = r := by
  constructor
  · intro h
    rcases mem_image.mp h with ⟨⟨x,y⟩,hxy,rfl⟩
    exact ⟨x,(mem_offDiag.mp hxy).1,y,(mem_offDiag.mp hxy).2.1,(mem_offDiag.mp hxy).2.2,rfl⟩
  · rintro ⟨x,hx,y,hy,hxy,rfl⟩
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hxy⟩,rfl⟩

end Directions.Chord
