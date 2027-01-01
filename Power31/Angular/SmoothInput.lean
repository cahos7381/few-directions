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

/-- On a flat parent, a coarse second-difference estimate and the
fine approximation share a single function R. Its argument is the
relative physical coordinate of the parent. -/
def SmoothControl : Prop :=
  ∀ H ρ : ℝ, 1 ≤ H → 0 < ρ → ρ ≤ 1/100 →
  ∃ (δ C : ℝ) (N : ℕ), 0 < δ ∧ 0 < C ∧
    ∀ {T : Table} {a n : ℕ}, N ≤ n → T.Sample a n H →
      flat T.f a n ≤ δ → T.E a n ≤ δ →
      ∃ R : ℝ → ℝ,
        (∀ s, 0 ≤ R s ∧ R s ≤ 1) ∧
        (∀ s d : ℝ, 0 ≤ d → d ≤ 1/2^32 → 1/3 ≤ s-d → s+d ≤ 2/3 →
          |R (s-d) - 2*R s + R (s+d)| ≤
            1/(1000*2^32) * flat T.f a n + C * T.E a n) ∧
        ∀ b m i : ℕ, Inside a n b m → b ≤ i → i ≤ b+m →
          rel T.f a n (T.f b) < rel T.f a n (T.f i) - ρ →
          rel T.f a n (T.f i) + ρ < rel T.f a n (T.f (b+m)) →
            |R (rel T.f a n (T.f i)) - ((i:ℝ)-a)/n| ≤
              2 * (m/(n:ℝ))*flat T.f b m + 8*T.E a n

end Directions.BandGap.Lift.Polar
