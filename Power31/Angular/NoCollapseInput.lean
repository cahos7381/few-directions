/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.CoarseInput

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# Rank intervals of fixed positive length cannot collapse
-/

def NoCollapse : Prop :=
  ∀ H η : ℝ, 1 ≤ H → 0 < η → ∃ σ δ : ℝ, ∃ N : ℕ, 0 < σ ∧ 0 < δ ∧
    ∀ {T : Table} {a n : ℕ}, N ≤ n → T.Sample a n H → T.Fine a n δ →
      T.E a n ≤ δ → ∀ i j : ℕ, a ≤ i → i ≤ j → j ≤ a+n →
        η*n ≤ (j:ℝ)-i →
        σ*(T.f (a+7*n/8)-T.f (a+n/8)) < T.f j-T.f i

end Directions.BandGap.Lift.Polar
