/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.AnchorTransfer

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-- Central flatness with a fixed (possibly very large) odd enlargement.
No product-size assumptions survive in this local formulation. -/
def CoarseFlat : Prop :=
  ∀ H ε : ℝ, 1 ≤ H → 0 < ε → ∃ z N : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ {T : Table} {a n : ℕ}, N ≤ n →
      T.Sample a ((2*z+1)*n) H →
      T.Fine a ((2*z+1)*n) δ →
      T.E a ((2*z+1)*n) ≤ δ →
      flat T.f (a+z*n) n ≤ ε

end Directions.BandGap.Lift.Polar
