/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexDet

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-- A row length, extended by zero outside the list. -/
def n (m : List ℕ) (i : ℕ) : ℕ := m[i]?.getD 0

/-- An initial subwindow, possibly shorter on each end spoke. -/
structure MixedPrefix (r m : List ℕ) : Prop where
  two : 2 ≤ r.length
  length : r.length ≤ m.length
  pos : ∀ i, i < r.length → 0 < n r i
  le : ∀ i, i < r.length → n r i ≤ n m i
  same : ∀ i, 0 < i → i+1 < r.length → n r i = n m i

theorem MixedPrefix.trans {s r m : List ℕ} (hs : MixedPrefix s r) (hr : MixedPrefix r m) :
    MixedPrefix s m where
  two := hs.two
  length := hs.length.trans hr.length
  pos := hs.pos
  le := fun i hi => (hs.le i hi).trans (hr.le i (hi.trans_le hs.length))
  same := fun i h hi => (hs.same i h hi).trans (hr.same i h (hi.trans_le hs.length))

/-- Primitive and sum labels, omitting the horizontal first direction. -/
def mixedLabels (m : List ℕ) (w : ℕ → ℕ → ℂ) : List ℂ :=
  (List.range (m.length-1)).flatMap fun i =>
    w (i+1) 0 :: (List.range (n m i)).flatMap fun a =>
      (List.range (n m (i+1))).map fun b => w i a + w (i+1) b

/-- Interior of the arc certainly unaffected by either end truncation. -/
def mixedInterior (m : List ℕ) (w : ℕ → ℕ → ℂ) (full : Bool) (z : ℂ) : Prop :=
  (full=true ∨ 0 < z.im * det (w 0 (n m 0-1) + w 1 0) z) ∧
  0 < z.im * det z (w (m.length-2) 0 + w (m.length-1) (n m (m.length-1)-1))

/-- Recognize a label by the index of its central spoke or open gap.
The condition on the final coefficient is the right truncation rule. -/
def MixedHit (m : List ℕ) (w : ℕ → ℕ → ℂ) (i j b : ℕ) (z : ℂ) : Prop :=
  ∃ k, i ≤ k ∧ k < j ∧
    ((i < k ∧ det z (w k 0) = 0) ∨
      ∃ c d, c < n m k ∧ d < n m (k+1) ∧ (k+1=j → d≤b) ∧
        det z (w k c + w (k+1) d) = 0)

structure MixedFacts (m : List ℕ) (w : ℕ → ℕ → ℂ) (full : Bool) : Prop where
  two : 2 ≤ m.length
  pos : ∀ i, i < m.length → 0 < n m i
  first : w 0 0 = 1
  second : w 1 0 = Complex.I
  horizontal : ∀ a, a < n m 0 → (w 0 a).im = 0
  radii : ∀ a b, a < b → b < n m 0 → (w 0 a).re < (w 0 b).re
  height : ∀ i a, 0 < i → i < m.length → a < n m i → 0 < (w i a).im
  radial : ∀ i a b, 0 < i → i < m.length → a < b → b < n m i →
    (w i a).im < (w i b).im
  along : ∀ i a b, i < m.length → a < n m i → b < n m i → det (w i a) (w i b) = 0
  order : ∀ i a j b, i < j → j < m.length → a < n m i → b < n m j →
    0 < det (w i a) (w j b)
  no_four : ∀ i, i+4 < m.length → (0 < i ∨ full=true) →
    n m i=1 → n m (i+1)=1 → n m (i+2)=1 → n m (i+3)=1 →
    ¬(turn (w i 0) (w (i+1) 0) (w (i+2) 0) = 0 ∧
      turn (w (i+1) 0) (w (i+2) 0) (w (i+3) 0) = 0)
  sums : ∀ i a j b, i < j → j < m.length → a < n m i → b < n m j →
    MixedHit m w i j b (w i a + w j b)
  diffs : ∀ i a j b, i < j → j < m.length → a < n m i → b < n m j →
    mixedInterior m w full (w i a - w j b) →
    MixedHit m w 0 (m.length-1) (n m (m.length-1)-1) (w i a-w j b)
  diagonal : ∀ i a b, i+1 < m.length → a+1 < n m i → b+1 < n m (i+1) →
    det (w i (a+1) + w (i+1) (b+1)) (w i a + w (i+1) b) = 0
  three : ∀ i, i+2 < m.length →
    let x := w i 0
    let y := w (i+1) (n m (i+1)-1)
    let z := w (i+2) 0
    det (x+z) (x+y)=0 ∨ det (x+z) y=0 ∨ det (x+z) (y+z)=0
  long_init : 3 ≤ m.length → n m 1=1 → ∀ b, 2 ≤ b → b < n m 0 →
    let r := -(w 2 0).re
    let a := (w 2 0).im
    let x := (w 0 b).re
    x=r ∨ (∃ c, c < b ∧ x=r+a*(w 0 c).re) ∨ (a≠1 ∧ x=r/(1-a))

structure MixedWindow (m : List ℕ) (w : ℕ → ℕ → ℂ) (full : Bool) : Prop extends
    MixedFacts m w full where
  sub : ∀ r, MixedPrefix r m → MixedFacts r w false

theorem MixedWindow.prefix {m r : List ℕ} {w : ℕ → ℕ → ℂ} {full : Bool}
    (H : MixedWindow m w full) (h : MixedPrefix r m) : MixedWindow r w false :=
  ⟨H.sub r h,fun _ hs => H.sub _ (hs.trans h)⟩

end Directions.Critical
