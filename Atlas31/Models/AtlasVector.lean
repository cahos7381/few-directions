/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalFamilies

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Shared exact coordinates for finite lists in a fixed real quadratic field. -/

namespace Atlas

/-- The two coordinates of a vector use a common integer denominator. -/
structure V where
  xa : ℤ
  xb : ℤ
  ya : ℤ
  yb : ℤ
  den : ℤ
  deriving DecidableEq, Inhabited, Repr

noncomputable def V.eval (d : ℕ) (p : V) : ℂ :=
  ⟨((p.xa:ℝ) + p.xb * Real.sqrt d) / p.den,
   ((p.ya:ℝ) + p.yb * Real.sqrt d) / p.den⟩

noncomputable def points (d : ℕ) (W : List (List V)) : Finset ℂ :=
  doubled (W.flatten.map (V.eval d)).toFinset

end Atlas


end Directions.Critical
