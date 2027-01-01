/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Jamison
public import Critical31.CentralSymmetry
public import Directions.Coordinates.Mantle27LiteralSlopes

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Literal

variable {P : Finset ℂ} {N : ℕ}

/-- Odd direction-critical sets stated in Cartesian slopes, with one vertical
label. Counts on the two parts of the central row of a tricolumnar array
are allowed to vanish. -/
theorem four_by_slopes (hn : 50 ≤ P.card) (ho : Odd P.card)
    (hp : ¬Collinear ℝ (P : Set ℂ)) :
    (slopes P).card = P.card - 1 ↔
      PolygonWithCenter P ∨ Bipencil P ∨ ExponentialCross P ∨ Tricolumnar P := by
  rw [card_slopes]
  exact jamison_explicit hn ho hp

/-- The optimal inclusive threshold for the classification, written with
Cartesian slopes and without an abstract criticality predicate. -/
theorem slopes_cutoff :
    (∀ Q : Finset ℂ, N ≤ Q.card → Odd Q.card → ¬Collinear ℝ (Q : Set ℂ) →
      ((slopes Q).card = Q.card - 1 ↔
       PolygonWithCenter Q ∨ Bipencil Q ∨ ExponentialCross Q ∨ Tricolumnar Q)) ↔
    50 ≤ N := by
  constructor
  · intro h
    by_contra! hN
    have hQ := h Seven.grid (by rw [Seven.card];omega)
      Seven.critical.odd Seven.critical.noncol
    apply Seven.outside
    exact (hQ.mp (by rw [card_slopes,Seven.directions,Seven.card])).symm
  exact fun h _ hn ho hp => four_by_slopes (h.trans hn) ho hp

theorem symmetry_by_slopes (hn : 14 ≤ P.card) (ho : Odd P.card)
    (hp : ¬Collinear ℝ (P : Set ℂ)) (hd : (slopes P).card = P.card - 1) :
    ∃ o ∈ P, ∀ z ∈ P, o+o-z ∈ P := by
  rw [card_slopes] at hd
  exact central_symmetry ⟨hp,ho,hd.le⟩ hn

end Directions.Critical
