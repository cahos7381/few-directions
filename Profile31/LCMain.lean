/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCExamples
public import Profile31.Any.CGAny

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! The isoperimetric constant of an algebraic multiplier.
We allow an arbitrary choice of marked or unmarked baseline at each size. -/

open Real Fibres

variable {q : ℂ}

theorem full_upper (hq : q≠0) (hi : IsAlgebraic ℚ q) : Upper q := by
  intro ε hε
  have h := mismatch_upper_mahler_nonzero hq (Height.primitive_nonzero q) (Height.primitive_root hi) hε
  simpa only [measure_identity,mismatch,add_assoc] using h

theorem triangle_law (hq : q≠0) : Test q (fun A => excess A (triangle q)) :=
  triangle_test hq (fun _ h₀ => by simpa only [mismatch,add_assoc] using triangle_price_any hq h₀)

theorem triangle_algebraic (hq : q≠0) (hi : IsAlgebraic ℚ q) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => (leastExcess (triangle q) k (mark k):ℝ)*log k/k)
      atTop (nhds (log (weightedMass q))) :=
  (triangle_law hq).profile hq hi (full_upper hq hi) mark

theorem pair_algebraic (hq : q≠0) (hi : IsAlgebraic ℚ q) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => (leastLoss (either q) k (mark k):ℝ)*log k/k)
      atTop (nhds (log (weightedMass q))) :=
  (either_test hq).profile hq hi (full_upper hq hi) mark

theorem outer_algebraic (hq : q≠0) (hi : IsAlgebraic ℚ q) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => (leastLoss (outer q) k (mark k):ℝ)*log k/k)
      atTop (nhds (log (weightedMass q))) :=
  (outer_test hq).profile hq hi (full_upper hq hi) mark

theorem worst_algebraic (hq : q≠0) (hi : IsAlgebraic ℚ q) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => (leastLoss (worst q) k (mark k):ℝ)*log k/k)
      atTop (nhds (log (weightedMass q))) :=
  (between hq _ (fun _ => le_rfl) (worst_le q)).profile hq hi (full_upper hq hi) mark

theorem sum_algebraic (hq : q≠0) (hi : IsAlgebraic ℚ q) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => (leastLoss (mismatch q) k (mark k):ℝ)*log k/k)
      atTop (nhds (log (weightedMass q))) :=
  (between hq _ (worst_le q) (fun _ => le_rfl)).profile hq hi (full_upper hq hi) mark

end LocalSize

end ComplexGap

end Directions.Critical
