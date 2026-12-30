/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.ScoreLocation
public import Lift30.Flows.OneWitness

/-!
# Heavy time labels on a stationary rank row
-/

@[expose] public section
noncomputable section
open Filter Finset Topology MeasureTheory
open Directions.BandGap.Lift Directions.BandGap.Lift.Rank Directions.BandGap.Lift.Rank.Paths

namespace Lift30.Second

variable {K J : Type*} [TopologicalSpace K] {R : Readout K} {w : World K}
  {u τ : ℤ → ℝ}

/-- Count labels with their multiplicities, before proving that the real times are distinct. -/
structure LabelSupply (S : Scene R w u τ J) (W : Set J) (η ρ M : ℝ) : Prop where
  active : ∀ k ∈ W, ∃ i l, i ≠ l ∧ swap w (S.tag k) i l
  finite : ∀ r, (labelWindow (τ ∘ S.tag) W r).Finite
  threshold : 0 ≤ M
  gap : 0 < η
  sparse : ∀ r, M < r → ∃ L : Finset J, 16*(L.card:ℝ) < ρ*r ∧
    ∀ i l, i ≠ l → |secTime (R.velocity w) u i l| < r →
      (∃ k ∈ W, swap w (S.tag k) i l) ∨ ∃ k ∈ L, swap w (S.tag k) i l
  meeting : ∀ k ∈ W, M < |τ (S.tag k)| → ∃ p q,
    η ≤ |R.velocity w p - R.velocity w q| ∧ swap w (S.tag k) p q ∧
      |u p - τ (S.tag k)*R.velocity w p| ≤ 8*|τ (S.tag k)|
  blocks : ∃ β γ : ℝ, 0 < β ∧ 0 < γ ∧ ∀ᶠ m : ℕ in atTop, ∃ L : Finset J,
    (∀ j, j ∈ L ↔ j ∈ W ∧ |τ (S.tag j)| ≤ m) ∧ SeparatedBlocks (τ ∘ S.tag) L m β γ
  rich : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ j ∈ W, |τ (S.tag j)| ≤ m →
    ∃ A : Finset ℤ, A ⊆ Tail.axis (4*m) ∧ δ*m ≤ (A.card:ℝ) ∧
      ∀ i ∈ A, ∃ l ∈ Tail.axis (4*m), swap w (S.tag j) i l ∧
        η ≤ |R.velocity w i - R.velocity w l|

end Lift30.Second

