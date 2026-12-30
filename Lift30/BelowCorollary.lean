/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.ProjectionMargin
public import Lift30.Linear

/-!
# Arbitrary configurations in general position below twice the cardinality
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift

open Rank Projection Literal Wiring Wiring.Sectors

theorem exclude : Exclusion := by
  intro c hc
  obtain ⟨N,hN⟩ := linear_chief 2 le_rfl
  refine ⟨N,fun P hg hn hm => hN P hg hn ?_⟩
  have ht := hm.trans (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg P.card : (0:ℝ) ≤ P.card))
  exact_mod_cast ht

theorem chief_below_two {c : ℝ} (hc : c < 2) :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card:ℝ) ≤ c * P.card → Chief P 2 :=
  exclude.chief hc

theorem ellipse_below_two {c : ℝ} (hc : c < 2) :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card:ℝ) ≤ c * P.card → EllipseOrCentre P :=
  exclude.ellipse hc

/-- Directions include the vertical. The size threshold may depend on ε. -/
theorem few_directions {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ P : Finset ℂ, NoThreeCollinear P → N ≤ P.card →
      ((slopes P).card:ℝ) ≤ (2-ε) * P.card →
      ∃ T : ℂ ≃ᵃ[ℝ] ℂ, ∀ p ∈ P, T p = 0 ∨ ‖T p‖ = 1 := by
  obtain ⟨N,hN⟩ := ellipse_below_two (show 2-ε < 2 by linarith)
  refine ⟨N,fun P hg hn hm => hN P (no_three_iff.mp hg) hn ?_⟩
  rwa [card_slopes] at hm

end Directions.BandGap.Lift
