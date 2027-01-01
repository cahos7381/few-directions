/-
Few Directions Project. Apache-2.0.
-/
import Critical31

open Directions Directions.Critical Directions.Literal
open scoped Classical

namespace CriticalClient

theorem classification (P : Finset ℂ) (hn : 50 ≤ P.card) (ho : Odd P.card)
    (hc : ¬Collinear ℝ (P : Set ℂ)) :
    (slopes P).card = P.card - 1 ↔
    PolygonWithCenter P ∨ Bipencil P ∨ ExponentialCross P ∨ Tricolumnar P :=
  four_by_slopes hn ho hc

theorem optimal (N : ℕ) :
    (∀ Q : Finset ℂ, N ≤ Q.card → Odd Q.card → ¬Collinear ℝ (Q : Set ℂ) →
      ((slopes Q).card = Q.card - 1 ↔
      PolygonWithCenter Q ∨ Bipencil Q ∨ ExponentialCross Q ∨ Tricolumnar Q)) ↔
    50 ≤ N :=
  slopes_cutoff

theorem reflection (P : Finset ℂ) (hn : 14 ≤ P.card) (ho : Odd P.card)
    (hp : ¬Collinear ℝ (P : Set ℂ)) (hd : (slopes P).card = P.card - 1) :
    ∃ o ∈ P, ∀ z ∈ P, o+o-z ∈ P :=
  symmetry_by_slopes hn ho hp hd

theorem counterexample : ∃ P : Finset ℂ, P.card = 49 ∧
    (slopes P).card = 48 ∧ Odd P.card ∧ ¬Collinear ℝ (P : Set ℂ) ∧ ¬FourFamilies P :=
  ⟨Seven.grid, Seven.card, (card_slopes _).trans Seven.directions, Seven.critical.odd,
    Seven.critical.noncol, Seven.outside⟩

#print axioms classification
#print axioms optimal
#print axioms reflection
#print axioms counterexample

end CriticalClient

#print axioms Directions.Critical.four_by_slopes
#print axioms Directions.Critical.slopes_cutoff
#print axioms Directions.Critical.symmetry_by_slopes
#print axioms Directions.Critical.jamison
#print axioms Directions.Critical.jamison_cutoff
#print axioms Directions.Critical.seven_square
#print axioms Directions.Critical.mixedGraph
#print axioms Directions.Critical.mixedSymbolic
#print axioms Directions.Critical.ScaledFan.singleton_models
#print axioms Directions.Critical.row_critical_iff
#print axioms Directions.Critical.cross_critical_iff
