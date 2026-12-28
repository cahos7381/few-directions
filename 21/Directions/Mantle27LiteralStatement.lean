module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The sharp three-halves question in ordinary Cartesian coordinates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical

namespace Directions.Literal


/-- Identify the real plane with ℂ, using `z.re` and `z.im` as its two coordinates.
A chord whose horizontal displacement is zero is vertical, encoded by `none`. -/
def slope (p q : ℂ) : Option ℝ :=
  if q.re = p.re then none else some ((q.im - p.im) / (q.re - p.re))

/-- Every pair of distinct points contributes its slope. A finset records each
slope once, including the possible vertical direction. -/
def slopes (P : Finset ℂ) : Finset (Option ℝ) :=
  P.offDiag.image (fun pq => slope pq.1 pq.2)

/-- Every triangle of distinct points has nonzero signed double area. -/
def NoThreeCollinear (P : Finset ℂ) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
    (q.re-p.re) * (r.im-p.im) ≠ (q.im-p.im) * (r.re-p.re)

/-- A single center and two independent real vectors give all the vertices.
The points of P may occupy any subset of these m positions. -/
def AffineRegularSubset (P : Finset ℂ) (m : ℕ) : Prop :=
  ∃ o u v : ℂ, LinearIndependent ℝ ![u,v] ∧
    ∀ p ∈ P, ∃ k : ℕ, k < m ∧
      p = o + Real.cos (2 * Real.pi * k / m) • u + Real.sin (2 * Real.pi * k / m) • v

/-- The strict threshold and infinitely many distinct cardinalities at equality. -/
def SharpRigidity : Prop :=
  (∃ N : ℕ, ∀ P : Finset ℂ, NoThreeCollinear P → N ≤ P.card →
    ((slopes P).card : ℝ) < 3 * ((P.card : ℝ) - 1) / 2 →
      3 ≤ (slopes P).card ∧ AffineRegularSubset P (slopes P).card) ∧
  Set.Infinite {n : ℕ | ∃ P : Finset ℂ, P.card = n ∧ NoThreeCollinear P ∧
    ((slopes P).card : ℝ) = 3 * ((n : ℝ) - 1) / 2 ∧
    ¬ AffineRegularSubset P (slopes P).card}

end Directions.Literal
