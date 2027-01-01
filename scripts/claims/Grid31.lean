/-
Few Directions Project. Apache-2.0.
-/
import Grid31

open Directions.Grid Filter
open scoped Classical

namespace GridClient

def extremum (N : ℕ) :=
  2*((2*((1+Nat.sqrt (24*N+1))/2)+1)/3)

theorem maxima : ∀ᶠ N : ℕ in atTop,
    IsGreatest {n : ℕ | ∃ F : Form ℝ, F.disc ≠ 0 ∧ (locus N F).card = n} (extremum N) ∧
    IsGreatest {n : ℕ | ∃ F : Form ℝ, F.disc ≠ 0 ∧ F.b ≠ 0 ∧ (locus N F).card = n}
      (extremum N-2) :=
  grid_maximum.and grid_oblique_maximum

theorem both_equalities : ∀ᶠ N : ℕ in atTop, ∀ F : Form ℝ,
    ((F.disc ≠ 0 ∧ (locus N F).card = extremum N) ↔
       ∃ p : Shape N, p.Matches F) ∧
    ((F.disc ≠ 0 ∧ F.b ≠ 0 ∧ (locus N F).card = extremum N-2) ↔
       ∃ p : Oblique.Copy N, p.Matches F) := by
  filter_upwards [grid_equality,grid_oblique_equality] with N h h' F
  unfold extremum
  rw [←count_formula]
  exact ⟨h.1 _,h'.1 _⟩

#print axioms maxima
#print axioms both_equalities

end GridClient

#print axioms Directions.Grid.grid_conics
#print axioms Directions.Grid.grid_gap
#print axioms Directions.Grid.grid_maximum
#print axioms Directions.Grid.grid_asymptotic
#print axioms Directions.Grid.grid_equality
#print axioms Directions.Grid.grid_full
#print axioms Directions.Grid.grid_oblique_maximum
#print axioms Directions.Grid.grid_oblique_equality
#print axioms Directions.Grid.grid_oblique_full
#print axioms Directions.Grid.Pell.uniform
#print axioms Directions.Grid.integralModel
