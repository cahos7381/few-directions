/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Exceptional.ExtraMixPart15

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Classification of the mixed half-turn away from initial ratios two and three. -/

namespace Atlas

/-- Every complete normalized mixed half-turn starting with two to five points
and then one point belongs to the extra list if the second radius on its
first ray is neither two nor three. -/
theorem Complete.exceptional {m : List ℕ} {w : Chart} (H : Complete m w)
    (h₀ : 2 ≤ n m 0) (h₁ : n m 0 ≤ 5) (hs : n m 1 = 1)
    (ha : (w 0 1).re ≠ 2) (hb : (w 0 1).re ≠ 3) :
    Listed extras (shape m w) :=
  Cert.Mixed.Extras.conclude Cert.Mixed.Extras.Data.n3_0 H h₀ h₁ hs ha hb

end Atlas


end Directions.Critical
