/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.PacketPairs

/-!
# Physical layouts sufficient for recovering a hidden direction
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

variable (P : Flow Ω)

def Rectangle (ω : Ω) (Q : ℤ → ℂ) (N H : ℕ) (t x u y : ℤ) : Prop :=
  ∃ v ∈ Tail.axis N, v ≠ y ∧ P.speed ω v = P.speed ω y ∧ Q v-Q u = Q y-Q x ∧
    P.Near ω H t x v ∧ P.Near ω H t u v

def Pencil (ω : Ω) (Q : ℤ → ℂ) (N H : ℕ) (t x u y : ℤ) : Prop :=
  ∃ Y ⊆ Tail.axis N, y ∈ Y ∧ 3 ≤ Y.card ∧ Collinear ℝ (↑(Y.image Q) : Set ℂ) ∧
    ∀ v ∈ Y, P.speed ω v = P.speed ω y ∧ P.Near ω H t x v ∧ P.Near ω H t u v

def Probes (ω : Ω) (N H l : ℕ) (t x u y : ℤ) : Prop :=
  ∃ Z ⊆ Tail.axis N, l ≤ Z.card ∧ (∀ z ∈ Z, ∀ w ∈ Z, P.speed ω z = P.speed ω w) ∧
    ∀ z ∈ Z, P.Near ω H t x z ∧ P.Near ω H t u z ∧ P.Near ω H t y z

def Patch (ω : Ω) (Q : ℤ → ℂ) (N H l : ℕ) (x y : ℤ) : Prop :=
  ∃ u ∈ Tail.axis N, u ≠ x ∧ P.speed ω u = P.speed ω x ∧
    P.Near ω H (P.contact ω x y) u y ∧
    (P.Rectangle ω Q N H (P.contact ω x y) x u y ∨
      P.Pencil ω Q N H (P.contact ω x y) x u y) ∧
    P.Probes ω N H l (P.contact ω x y) x u y

def uncovered (ω : Ω) (Q : ℤ → ℂ) (L N T H l : ℕ) :=
  (P.events ω L N T).filter fun p => ¬P.Patch ω Q N H l p.1 p.2

end Flow

end Directions.BandGap.Lift.Rank.Wild
