/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SampleCost
public import Power31.Angular.SquareInput

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-- A block selection criterion for genuine products. The scale restriction
only removes windows too small in comparison with a single slope atom. -/
def AngularBudget : Prop :=
  ∀ C q : ℕ, ∃ (A : ℕ) (D : ℝ), 0 < A ∧ 0 < D ∧
    ∀ {P : Finset ℂ} {T : Table} {B b d : ℕ},
      T.On P C → LineBound P B → B^2 ≤ T.small → A*(B+1)*T.N ≤ b →
      ∃ (G : Finset ℕ) (c : ℕ → ℝ),
        G ⊆ range T.M ∧ q*(range T.M \ G).card ≤ T.M ∧
        (∀ i ∈ G, Comparable T.M T.N A (T.label P) i) ∧
        Ledger T.M b d G T.f c ∧
        (∑ r ∈ range d, c r) ≤ D*T.M

end Directions.BandGap.Lift.Polar
