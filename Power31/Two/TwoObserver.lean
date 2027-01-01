/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AnglePower

/-!
# The global observation estimate used in the two-speed argument
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.TwoObserver

open Wiring Rank.Projection

def delta (a b : ℕ) := a-b + (b-a)

def horizontal (x y : ℂ) := |y.re - x.re|

def horizon (P : Finset ℂ) (e : ℂ × ℂ) (u : ℂ) :=
  1 + delta (tick P e.1 e.2) (tick P e.1 u)

def gap (P : Finset ℂ) (t : ℕ) (x p : ℂ) :=
  level (tilt P t) p - level (tilt P t) x

def strip (P : Finset ℂ) (t : ℕ) (x : ℂ) (w : ℝ) (up : Bool) :=
  P.filter fun p =>
    let d := gap P t x p
    if up then 0 ≤ d ∧ d ≤ w else 0 ≤ -d ∧ -d ≤ w

/-- The near companion with one-sided projection control.
The two costs A,c are fixed positive integers. -/
def Support (P X : Finset ℂ) (R A c k b : ℕ) (e : ℂ × ℂ) (u : ℂ) :=
  let x := e.1
  let y := e.2
  let t := tick P x y
  let d := tick P x u
  let r := horizontal x y
  let s := horizontal x u
  u ∈ X ∧ x ≠ u ∧ s ≤ r ∧ b ≤ horizon P e u ∧ horizon P e u ≤ R ∧
    ∃ j < (slopeSet P).card, delta t j = A*k ∧
      let W := |tilt P j - tilt P t| / 4
      s*|tilt P d - tilt P t| ≤ 8*W*r ∧
        ∃ up : Bool, (strip P t x (W*r) up).card ≤ c*k

def row (P X : Finset ℂ) (x u : ℂ) :=
  X.filter fun w => x ≠ w ∧ tick P x w = tick P x u ∧
    horizontal x w ≤ horizontal x u

def onLine (P X : Finset ℂ) (R A c k : ℕ) (e : ℂ × ℂ) :=
  ∃ u, Support P X R A c k (k^2) e u ∧ k ≤ (row P X e.1 u).card

def inRatio (P X : Finset ℂ) (R A c b : ℕ) (α : ℝ) (e : ℂ × ℂ) :=
  ∃ u, Support P X R A c 1 b e u ∧ e.1 + α • (u-e.1) ∈ X

/-- The two endpoint roles are fixed within each board. -/
structure Block (P X Y : Finset ℂ) (E F : Finset (ℂ × ℂ)) (K : ℕ) : Prop where
  left : X ⊆ P
  right : Y ⊆ P
  sign : (∀ x ∈ X, ∀ y ∈ Y, x.re < y.re) ∨ (∀ x ∈ X, ∀ y ∈ Y, y.re < x.re)
  narrow : ∀ x ∈ X, ∀ u ∈ X, ∀ y ∈ Y, 4*horizontal x u ≤ horizontal x y
  edges : F ⊆ X ×ˢ Y
  short : ∀ e ∈ F, Angles.Short P K e
  chosen : F ⊆ E ∨ F ⊆ E.image Prod.swap

/-- The cutoff R is supplied before the observation family is chosen. -/
structure Colors (P X Y : ℕ → Finset ℂ) (E F : ℕ → Finset (ℂ × ℂ))
    (R : ℕ → ℕ) (K d : ℕ) : Prop where
  block : ∀ᶠ n in atTop, Block (P n) (X n) (Y n) (E n) (F n) K
  dense : ∀ᶠ n in atTop, (P n).card^2 ≤ d*(F n).card
  lines : ∀ A c q : ℕ, 0 < A → 0 < c → ∀ᶠ k : ℕ in atTop, ∀ᶠ n in atTop,
    q*((F n).filter (onLine (P n) (X n) (R n) A c k)).card ≤ (P n).card^2
  ratios : ∀ A c q : ℕ, 0 < A → 0 < c → ∀ α : ℝ, α ≠ 0 → α ≠ 1 →
    ∀ᶠ b : ℕ in atTop, ∀ᶠ n in atTop,
      q*((F n).filter (inRatio (P n) (X n) (R n) A c b α)).card ≤ (P n).card^2

def Supply (P : ℕ → Finset ℂ) (R : ℕ → ℕ) : Prop :=
  ∀ (E : ℕ → Finset (ℂ × ℂ)) (q : ℕ),
    (∀ᶠ n in atTop, E n ⊆ (P n).offDiag ∧ (P n).card^2 ≤ q*(E n).card) →
    ∃ (φ : ℕ → ℕ) (X Y : ℕ → Finset ℂ) (F : ℕ → Finset (ℂ × ℂ))
      (K d : ℕ), StrictMono φ ∧ 0 < K ∧ 0 < d ∧ Colors (P ∘ φ) X Y (E ∘ φ) F (R ∘ φ) K d

end Directions.BandGap.Lift.TwoObserver
