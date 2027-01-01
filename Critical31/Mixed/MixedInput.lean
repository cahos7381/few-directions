/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Mixed.MixedLabels
public import Critical31.Rational.CriticalWindowFrame

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-- The two symbolic initial tests. -/
structure MixedSymbolic : Prop where
  short : ∀ {m : List ℕ} {w : ℕ → ℕ → ℂ}, MixedWindow m w false →
    n m 0=2 → n m 1=1 → 3 ≤ m.length → 11 ≤ m.sum → (w 0 1).re=2 ∨ (w 0 1).re=3
  long : ∀ {m : List ℕ} {w : ℕ → ℕ → ℂ}, MixedWindow m w false →
    n m 0=6 → n m 1=1 → 3 ≤ m.length → 9 ≤ m.sum → (w 0 1).re=2 ∨ (w 0 1).re=3

/-- One new point, either on a new ray or extending the last ray. -/
def MixedGrow (m r : List ℕ) : Prop :=
  r=m++[1] ∨ r=m.dropLast++[n m (m.length-1)+1]

def mixedShift (w : ℕ → ℕ → ℂ) (k i a : ℕ) : ℂ :=
  IndexedSpokes.frame (w k 0) (w (k+1) 0) (w (k+i) a)

/-- A certificate of recursive extension. The vector at equal rank
has the same preimage in both frames. -/
structure MixedGraph where
  State : List ℕ → (ℕ → ℕ → ℂ) → ℕ → ℂ → Prop
  seed : ∀ {m : List ℕ} {w : ℕ → ℕ → ℂ}, MixedWindow m w false →
    n m 0=2 → n m 1=1 → ((w 0 1).re=2 ∨ (w 0 1).re=3) → m.sum=24 →
    ∃ r z, State (m.drop 1) (mixedShift w 1) r z
  bound : ∀ {m w r z}, State m w r z → 22 ≤ m.sum ∧ m.sum ≤ 24
  pos : ∀ {m w r z}, State m w r z → 0 < det z (w (m.length-1) 0)
  step : ∀ {m w r z m'}, State m w r z → MixedWindow m' w true → MixedGrow m m' →
    ∃ k r' z', k+1 < m'.length ∧ State (m'.drop k) (mixedShift w k) r' z' ∧
      (r'<r ∨ r'=r ∧ z'=IndexedSpokes.frame (w k 0) (w (k+1) 0) z)
  long : ∀ {m : List ℕ} {w : ℕ → ℕ → ℂ}, MixedWindow m w false →
    n m 0=4 → n m 1=1 → ((w 0 1).re=2 ∨ (w 0 1).re=3) → 7 ≤ m.sum ∧ m.sum ≤ 10 →
    ∀ i, 0 < i → i < m.length → n m i=1 ∧ (w i 0).im=1

end Directions.Critical
