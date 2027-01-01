/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Fan.OrderedFan
public import Critical31.Rational.CriticalRatio

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-- A normalized list of occupied rays. D stores the unoriented directions
in the complex code used by the direction library. A contains positive
radii with minimum 1. T records the alternating scale of opposite rays. -/
structure IndexedSpokes where
  s : ℕ
  p : ℤ → ℂ
  A : ℤ → Finset ℝ
  T : ℝ
  D : Finset ℂ
  two : 2 ≤ s
  scale : 1 ≤ T
  odd : 1 < T → Odd s
  ne : ∀ i : ℤ, p i ≠ 0
  turn : ∀ i : ℤ, p (i+s) = -p i
  period : ∀ i : ℤ, A (i+s) = A i
  order : ∀ i j : ℤ, i < j → j < i+s → 0 < det (p i) (p j)
  one : ∀ i : ℤ, 1 ∈ A i
  least : ∀ i : ℤ, ∀ a ∈ A i, 1 ≤ a
  along : ∀ i : ℤ, code (p i) ∈ D
  sat : ∀ i : ℤ, ∃ V, Saturated (A i) (A (i+1)) V
  gap : ∀ (i : ℤ) (w : ℂ), code w ∈ D → 0 < det (p i) w → 0 < det w (p (i+1)) →
    ∃ a ∈ A i, ∃ b ∈ A (i+1), ∃ r : ℝ, 0 < r ∧ w = r • (a • p i + b • p (i+1))
  evenDir : ∀ i j : ℤ, i < j → j < i+s → Even (j-i) →
    ∀ a ∈ A i, ∀ b ∈ A j,
      code (a • p i - b • p j) ∈ D ∧
      code (a • p i + T • (b • p j)) ∈ D ∧ code (T • (a • p i) + b • p j) ∈ D
  oddDir : ∀ i j : ℤ, i < j → j < i+s → Odd (j-i) →
    ∀ a ∈ A i, ∀ b ∈ A j,
      code (a • p i + b • p j) ∈ D ∧
      code (T • (b • p j) - a • p i) ∈ D ∧ code (b • p j - T • (a • p i)) ∈ D

namespace IndexedSpokes

def d (C : IndexedSpokes) (i : ℤ) := (C.A i).card
def weight (C : IndexedSpokes) := ∑ i ∈ range C.s, C.d i
def M (C : IndexedSpokes) (i : ℤ) := (C.A i).max' ⟨1,C.one i⟩

end IndexedSpokes

end Directions.Critical
