module

public import Directions.Coordinates.Mantle27LiteralBridge

/-!
# Reader-facing theorem with the project's threshold assertion as its only input
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical

namespace Directions.Literal


/-- The only argument is exactly the type of `Directions.jamison_sharp_threshold`.
The conclusion has no project-defined notion of lines, affine equivalence or roots. -/
theorem sharp_rigidity_of_project (h :
    (∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      2*(lines P).card+3 < 3*P.card → ∃ L : PlaneMap, P.image L ⊆ roots (lines P).card) ∧
    (∀ N : ℕ, ∃ P : Finset ℂ, N ≤ P.card ∧ General P ∧ SingleInterior P 0 ∧
      2*(lines P).card+3 = 3*P.card ∧ ¬ ∃ L : PlaneMap, P.image L ⊆ roots (lines P).card)) :
    SharpRigidity := by
  refine ⟨strict_iff.mpr h.1,(equality_iff.mpr h.2).mono ?_⟩
  rintro n ⟨P,hn,hp,_,he,hf⟩
  exact ⟨P,hn,hp,he,hf⟩

/-- The same assertion with explicit typed cardinalities n and m. -/
theorem explicit_of_project (h :
    (∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      2*(lines P).card+3 < 3*P.card → ∃ L : PlaneMap, P.image L ⊆ roots (lines P).card) ∧
    (∀ N : ℕ, ∃ P : Finset ℂ, N ≤ P.card ∧ General P ∧ SingleInterior P 0 ∧
      2*(lines P).card+3 = 3*P.card ∧ ¬ ∃ L : PlaneMap, P.image L ⊆ roots (lines P).card)) :
    (∃ N : ℕ, ∀ n m : ℕ, ∀ P : Finset ℂ,
      P.card = n → (slopes P).card = m → NoThreeCollinear P → N ≤ n →
      (m : ℝ) < 3 * ((n : ℝ) - 1) / 2 → 3 ≤ m ∧ AffineRegularSubset P m) ∧
    Set.Infinite {n : ℕ | ∃ m : ℕ, ∃ P : Finset ℂ,
      P.card = n ∧ (slopes P).card = m ∧ NoThreeCollinear P ∧
      (m : ℝ) = 3 * ((n : ℝ) - 1) / 2 ∧ ¬ AffineRegularSubset P m} := by
  obtain ⟨⟨N,hs⟩,he⟩ := sharp_rigidity_of_project h
  refine ⟨⟨N,?_⟩,he.mono ?_⟩
  · rintro _ _ P rfl rfl
    exact hs P
  rintro n ⟨P,hn,hp,hm,hf⟩
  exact ⟨(slopes P).card,P,hn,rfl,hp,hm,hf⟩

end Directions.Literal
