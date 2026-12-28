module

public import Directions.Occupancy.Boundary

/-!
# Direct formulation without direction codes or geometric model predicates

The main statement below only uses standard Mathlib predicates in its type.
In particular it includes vertical lines and counts antiparallel chords once.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

/-- The directions viewed simply as a set of subspaces. -/
theorem lines_as_set (P : Finset ℂ) :
    {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x - y} : Set ℂ)} = ↑(lines P) := by
  classical
  ext L
  simp only [mem_coe, lines, mem_image, Prod.exists, mem_offDiag, ray, Set.mem_ofPred_eq]
  grind

theorem literal_spectrum (n : ℕ) :
    {m : ℕ | ∃ P : Finset ℂ, P.card = n ∧
       (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
         ¬ Collinear ℝ ({x, y, z} : Set ℂ)) ∧
       (∃! x, x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))) ∧
       {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
         L = Submodule.span ℝ ({x - y} : Set ℂ)}.ncard = m} = spectrum n := by
  ext m
  simp only [spectrum, Set.mem_ofPred_eq, lines_as_set, Set.ncard_coe_finset]
  constructor
  · rintro ⟨P, hn, hg, ⟨p, ⟨hp, hi⟩, hu⟩, hm⟩
    exact ⟨P, p, hn, hg, (single_iff_unique hg).mpr
      ⟨hp, hi, fun x hx he => hu x ⟨hx, he⟩⟩, hm⟩
  · rintro ⟨P, p, hn, hg, hi, hm⟩
    obtain ⟨hp, he, hu⟩ := (single_iff_unique hg).mp hi
    exact ⟨P, hn, hg, ⟨p, ⟨hp, he⟩, fun x hx => hu x hx.1 hx.2⟩, hm⟩

/-- The extremal problem, with no project-specific definitions in the statement. -/
theorem one_interior_point :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      IsLeast {m : ℕ | ∃ P : Finset ℂ, P.card = n ∧
        (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
          ¬ Collinear ℝ ({x, y, z} : Set ℂ)) ∧
        (∃! x, x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))) ∧
        {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
          L = Submodule.span ℝ ({x - y} : Set ℂ)}.ncard = m}
        (6 * (n / 4) + 3) := by
  refine ⟨threshold, fun n hn => ?_⟩
  rw [literal_spectrum]
  exact minimum hn

end Directions
