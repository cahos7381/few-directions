/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildSubpower
public import Frontier.Windows.AngleBound

/-!
# Two finite estimates for supported observations

The horizon H is a bound on one plus the distance between genuine
columns. The parameter m counts other points, excluding the anchor.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Wild.Drawing

def ratioEdges (P : Finset ℂ) (L b H : ℕ) (A Λ α : ℝ) : Finset (ℂ × ℂ) :=
  P.offDiag.filter fun e =>
    TwoSided P A L e ∧ ∃ u ∈ P, e.1 ≠ u ∧ ∃ z ∈ P,
      Rich.combine (1-α) α (e.1,u) = z ∧
      (e.1 ≠ z → tick P e.1 z = tick P e.1 u) ∧
      b ≤ length P (e.1,u) e.2 ∧ length P (e.1,u) e.2 ≤ H ∧
      length P (e.1,u) e.2 * reach e.1 u ≤ Λ * reach e.1 e.2 ∧
      length P (e.1,u) e.2 * reach e.1 z ≤ Λ * reach e.1 e.2

def lineEdges (P : Finset ℂ) (L m H : ℕ) (A Λ : ℝ) : Finset (ℂ × ℂ) :=
  P.offDiag.filter fun e =>
    TwoSided P A L e ∧ ∃ u ∈ P, e.1 ≠ u ∧
      m^2 ≤ length P (e.1,u) e.2 ∧ length P (e.1,u) e.2 ≤ H ∧
      ∃ Z ⊆ P, u ∈ Z ∧ m ≤ Z.card ∧ ∀ z ∈ Z,
        e.1 ≠ z ∧ tick P e.1 z = tick P e.1 u ∧
        length P (e.1,u) e.2 * reach e.1 z ≤ Λ * m * reach e.1 e.2

structure ObserverBounds (P : ℕ → Finset ℂ) : Prop where
  ratio : ∀ {A Λ α : ℝ}, 1 ≤ A → 1 ≤ Λ → α ≠ 0 → α ≠ 1 →
    ∀ (L q : ℕ) {H : ℕ → ℕ}, Subpower H (fun n => (P n).card) →
      ∃ b : ℕ, ∀ᶠ n in atTop, q * (ratioEdges (P n) L b (H n) A Λ α).card < (P n).card^2
  line : ∀ {A Λ : ℝ}, 1 ≤ A → 1 ≤ Λ →
    ∀ (L q : ℕ) {H : ℕ → ℕ}, Subpower H (fun n => (P n).card) →
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n in atTop,
        q * (lineEdges (P n) L m (H n) A Λ).card < (P n).card^2

end Directions.BandGap.Lift.Angles
