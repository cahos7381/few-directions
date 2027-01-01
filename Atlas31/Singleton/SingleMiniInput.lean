/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Singleton.SingleWindow
public import Atlas31.Models.AtlasSingles

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

def miniShape (s : ℕ) (w : ℕ → ℂ) := doubled ((List.range s).map w).toFinset

/-- A whole half-turn of singleton spokes, with its closing direction. -/
structure SingleMini (C : IndexedSpokes) (l : ℤ) (w : ℕ → ℂ) : Prop where
  first : w 0 = 1
  second : w 1 = Complex.I
  rec_iff : ∀ (i : ℕ) (a r : ℝ), C.Rec (l+i) a r ↔
    w (i+2) = a • w (i+1) - r • w i
  order : ∀ i j, i < j → j < C.s → 0 < det (w i) (w j)
  height : ∀ j, 0 < j → j < C.s → 0 < (w j).im
  no_four : ∀ i, i+3 < C.s → ¬(Directions.turn (w i) (w (i+1)) (w (i+2)) = 0 ∧
    Directions.turn (w (i+1)) (w (i+2)) (w (i+3)) = 0)
  sums : ∀ i m, i < m → m < C.s → ∃ u ∈ sumLabels w i m, det (w i+w m) u = 0
  diffs : ∀ i j m, i < j → j ≤ m → m < C.s →
    0 < (w i-w j).im * det (w i-w j) (w m) →
    ∃ u ∈ sumLabels w 0 m, det (w i-w j) u = 0
  extend : ∀ (m : ℕ) (aa : Bool), 4 ≤ m → m < C.s → (aa = true → C.AllA) →
    Directions.turn (w 0) (w 1) (w 2) ≠ 0 →
    ∃ j : ℕ, j < 3 ∧ j ≠ m-2 ∧
    ∃ u ∈ leadLines w m aa, ∃ v ∈ linesTo w j m, det u v ≠ 0 ∧
    w m = (det (w (m-2) - w j) v / det u v) • u - w (m-2)
  low : 4 ≤ C.s
  high : C.s ≤ 8
  close : ∀ i j, i < j → j < C.s →
    ∃ u ∈ (w 0 :: fixedLabels w 0 C.s) ++ [w (C.s-1) - w 0], det (w i - w j) u = 0
  cyclic : ∀ i : ℤ, ¬(Directions.turn (C.p i) (C.p (i+1)) (C.p (i+2)) = 0 ∧
    Directions.turn (C.p (i+1)) (C.p (i+2)) (C.p (i+3)) = 0)
  negative : ∀ i, w (i+C.s) = -w i
  no_four_all : ∀ i, ¬(Directions.turn (w i) (w (i+1)) (w (i+2)) = 0 ∧
    Directions.turn (w (i+1)) (w (i+2)) (w (i+3)) = 0)
  nonrow : ¬ Tricolumnar (miniShape C.s w)

/-- Finite classification from the six starting pairs. -/
structure MiniStarts : Prop where
  row0 : ∀ {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {t : ℝ},
    C.SingleMini l w → 0 < t → C.BA l (1+t) 2 → Atlas.Listed Atlas.singles (miniShape C.s w)
  row1 : ∀ {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {t : ℝ},
    C.SingleMini l w → 0 < t → C.BA l (1+t) (1+t) → Atlas.Listed Atlas.singles (miniShape C.s w)
  row2 : ∀ {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {t : ℝ},
    C.SingleMini l w → 0 < t → C.BA l (1+t) (2*t) → Atlas.Listed Atlas.singles (miniShape C.s w)
  row3 : ∀ {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {t : ℝ},
    C.SingleMini l w → 0 < t → C.BA l 2 (2+t) → Atlas.Listed Atlas.singles (miniShape C.s w)
  row4 : ∀ {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {t : ℝ},
    C.SingleMini l w → 0 < t → C.BA l (1+t) (2/t) → Atlas.Listed Atlas.singles (miniShape C.s w)
  row5 : ∀ {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {t : ℝ},
    C.SingleMini l w → 0 < t → C.AllA → C.AA l (2+t) 1 → Atlas.Listed Atlas.singles (miniShape C.s w)

end IndexedSpokes

end Directions.Critical
