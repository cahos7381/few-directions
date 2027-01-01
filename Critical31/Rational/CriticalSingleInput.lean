/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Rational.CriticalAsymCore

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Interfaces for the finite singleton-window certificates. -/

namespace IndexedSpokes

variable (C : IndexedSpokes) {i : ℤ} {a b c d u v x y r t : ℝ} {w : ℂ}

/-- The hypotheses shared by every window. -/
structure SingleContext (C : IndexedSpokes) : Prop where
  count : 9 ≤ C.s
  symm : C.T = 1
  single : ∀ i : ℤ, C.d i = 1
  no_four : ∀ i : ℤ, ¬(Directions.turn (C.p i) (C.p (i+1)) (C.p (i+2)) = 0 ∧
    Directions.turn (C.p (i+1)) (C.p (i+2)) (C.p (i+3)) = 0)

/-- Every letter is of type A. -/
def AllA (C : IndexedSpokes) := ∀ i : ℤ, ∃ a : ℝ, 0 < a ∧ C.Rec i a 1

def BA (C : IndexedSpokes) (i : ℤ) (k c : ℝ) :=
  C.Rec i (1-1/k) (1/k) ∧ C.Rec (i+1) c 1

def AA (C : IndexedSpokes) (i : ℤ) (a b : ℝ) :=
  C.Rec i a 1 ∧ C.Rec (i+1) b 1

def CB4 (C : IndexedSpokes) (i : ℤ) :=
  C.Rec (i+2) 3 4 ∧ C.Rec (i+3) (1-1/4) (1/4)

/-- The six symbolic windows of Table 2. In the last one all letters are A. -/
structure SymbolicWindows (C : IndexedSpokes) : Prop where
  row0 : ∀ (i : ℤ) (t : ℝ), 0 < t → C.BA i (1+t) 2 → False
  row1 : ∀ (i : ℤ) (t : ℝ), 0 < t → C.BA i (1+t) (1+t) → t = 3
  row2 : ∀ (i : ℤ) (t : ℝ), 0 < t → C.BA i (1+t) (2*t) → t = 2
  row3 : ∀ (i : ℤ) (t : ℝ), 0 < t → C.BA i 2 (2+t) → t = 2 ∨ t = 4
  row4 : ∀ (i : ℤ) (t : ℝ), 0 < t → C.BA i (1+t) (2/t) → False
  row5 : C.AllA → ∀ (i : ℤ) (t : ℝ), 0 < t → C.AA i (2+t) 1 → t = 1 ∨ t = 2

/-- The six exceptional-parameter windows. All letter types may occur. -/
structure RationalWindows (C : IndexedSpokes) : Prop where
  ba44 : ∀ i : ℤ, C.BA i 4 4 → C.CB4 i
  ba34 : ∀ i : ℤ, C.BA i 3 4 → C.CB4 i ∨ C.AA (i+2) 1 4
  ba24 : ∀ i : ℤ, C.BA i 2 4 → False
  ba26 : ∀ i : ℤ, C.BA i 2 6 → False
  aa31 : ∀ i : ℤ, C.AA i 3 1 → C.AA (i+2) 4 1
  aa41 : ∀ i : ℤ, C.AA i 4 1 → C.AA (i+2) 4 1

end IndexedSpokes

end Directions.Critical
