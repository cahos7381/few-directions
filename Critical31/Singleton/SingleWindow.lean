/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Rational.CriticalSingleInput

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

/-- Consecutive labels starting with the gap after i, ending with
the occupied ray m-1, omitting both endpoint directions. -/
def fixedLabels (w : ℕ → ℂ) (i m : ℕ) : List ℂ :=
  (List.range' (i+1) (m-(i+1))).flatMap fun k => [w (k-1) + w k, w k]

def sumLabels (w : ℕ → ℂ) (i m : ℕ) : List ℂ :=
  fixedLabels w i m ++ [w (m-1) + w m]

def linesTo (w : ℕ → ℂ) (i m : ℕ) : List ℂ :=
  fixedLabels w i m ++ [w (m-1) - w i]

def leadLines (w : ℕ → ℂ) (m : ℕ) (aa : Bool) : List ℂ :=
  if aa then [w (m-1)] else linesTo w (m-2) m

structure SingleWindow (C : IndexedSpokes) (l : ℤ) (w : ℕ → ℂ) : Prop where
  first : w 0 = 1
  second : w 1 = Complex.I
  rec_iff : ∀ (i : ℕ) (a r : ℝ), C.Rec (l+i) a r ↔
    w (i+2) = a • w (i+1) - r • w i
  order : ∀ i j, i < j → j < 9 → 0 < det (w i) (w j)
  height : ∀ j, 0 < j → j < 9 → 0 < (w j).im
  no_four : ∀ i, i+3 < 9 → ¬(Directions.turn (w i) (w (i+1)) (w (i+2)) = 0 ∧
    Directions.turn (w (i+1)) (w (i+2)) (w (i+3)) = 0)
  sums : ∀ i m, i < m → m < 9 → ∃ u ∈ sumLabels w i m, det (w i+w m) u = 0
  diffs : ∀ i j m, i < j → j ≤ m → m < 9 →
    0 < (w i-w j).im * det (w i-w j) (w m) →
    ∃ u ∈ sumLabels w 0 m, det (w i-w j) u = 0
  extend : ∀ (m : ℕ) (aa : Bool), 4 ≤ m → m < 9 → (aa = true → C.AllA) →
    Directions.turn (w 0) (w 1) (w 2) ≠ 0 →
    ∃ j : ℕ, j < 3 ∧ j ≠ m-2 ∧
    ∃ u ∈ leadLines w m aa, ∃ v ∈ linesTo w j m, det u v ≠ 0 ∧
    w m = (det (w (m-2) - w j) v / det u v) • u - w (m-2)

def WindowExistence (C : IndexedSpokes) : Prop :=
  ∀ l : ℤ, ∃ w : ℕ → ℂ, C.SingleWindow l w

end IndexedSpokes

end Directions.Critical
