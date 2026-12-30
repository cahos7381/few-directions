/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.PacketLayouts
public import Frontier.Windows.CapMarksFree

/-!
# Two-velocity short windows and marked conic exceptions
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

def Duo (ω : Ω) (Q : ℤ → ℂ) (N H : ℕ) (x y : ℤ) : Prop :=
  ∃ u ∈ Tail.axis N, u ≠ x ∧ P.speed ω u = P.speed ω x ∧
    P.Near ω H (P.contact ω x y) u y ∧
    (P.Rectangle ω Q N H (P.contact ω x y) x u y ∨
      P.Pencil ω Q N H (P.contact ω x y) x u y)

def exchanges (ω : Ω) (N T : ℕ) :=
  (Tail.axis N ×ˢ Tail.axis N).filter fun p =>
    P.speed ω p.1 ≠ P.speed ω p.2 ∧ P.contact ω p.1 p.2 ∈ Tail.axis T

def skipped (ω : Ω) (Q : ℤ → ℂ) (X : Finset ℂ) (N T H k t : ℕ) :=
  (P.exchanges ω N T).filter fun p =>
    (Q p.1,Q p.2) ∉ CapMarks.gpTagged X k t ∧ ¬P.Duo ω Q N H p.1 p.2

end Flow

end Directions.BandGap.Lift.Rank.Wild
