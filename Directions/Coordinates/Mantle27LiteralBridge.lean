module

public import Directions.Coordinates.Mantle27LiteralFrame

/-!
# Logical equivalences and the exact scope of the equality witnesses
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical

namespace Directions.Literal


variable {P : Finset ℂ} {p q r s u v : ℂ} {m n k : ℕ}

theorem slope_polygon_iff :
    AffineRegularSubset P (slopes P).card ↔
      ∃ L : PlaneMap, P.image L ⊆ roots (lines P).card := by
  rw [card_slopes,affine_regular_iff]

theorem strict_iff :
    (∃ N : ℕ, ∀ P : Finset ℂ, NoThreeCollinear P → N ≤ P.card →
      ((slopes P).card : ℝ) < 3 * ((P.card : ℝ) - 1) / 2 →
        3 ≤ (slopes P).card ∧ AffineRegularSubset P (slopes P).card) ↔
    (∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      2*(lines P).card+3 < 3*P.card → ∃ L : PlaneMap, P.image L ⊆ roots (lines P).card) := by
  constructor
  · rintro ⟨N,h⟩
    refine ⟨N,fun P hp hn ht => ?_⟩
    rw [← card_slopes] at ht
    exact slope_polygon_iff.mp (h P (no_three_iff.mpr hp) hn (threshold_lt.mpr ht)).2
  rintro ⟨N,h⟩
  refine ⟨max 3 N,fun P hp hn ht => ?_⟩
  rw [threshold_lt,card_slopes] at ht
  have he := slope_polygon_iff.mpr (h P (no_three_iff.mp hp) ((le_max_right ..).trans hn) ht)
  exact ⟨((le_max_left ..).trans hn).trans he.card_le,he⟩

/-- The project gives a stronger family of witnesses, each with a unique
interior point at the origin. Keeping this condition on both sides makes
the conversion an equivalence. -/
theorem equality_iff :
    Set.Infinite {n : ℕ | ∃ P : Finset ℂ, P.card = n ∧ NoThreeCollinear P ∧
      SingleInterior P 0 ∧ ((slopes P).card : ℝ) = 3 * ((n : ℝ) - 1) / 2 ∧
      ¬ AffineRegularSubset P (slopes P).card} ↔
    (∀ N : ℕ, ∃ P : Finset ℂ, N ≤ P.card ∧ General P ∧ SingleInterior P 0 ∧
      2*(lines P).card+3 = 3*P.card ∧ ¬ ∃ L : PlaneMap, P.image L ⊆ roots (lines P).card) := by
  constructor
  · intro hs N
    obtain ⟨n,⟨P,rfl,hp,hi,he,hf⟩,hn⟩ := hs.exists_gt N
    rw [threshold_eq,card_slopes] at he
    exact ⟨P,hn.le,no_three_iff.mp hp,hi,he,mt slope_polygon_iff.mpr hf⟩
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨P,hn,hp,hi,he,hf⟩ := h (N+1)
  rw [← card_slopes] at he
  exact ⟨P.card,⟨P,rfl,no_three_iff.mpr hp,hi,threshold_eq.mpr he,
    mt slope_polygon_iff.mp hf⟩,hn⟩

end Directions.Literal
