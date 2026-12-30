/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.DrawingAll
public import Lift30.Ranks.RecoverMarks
public import Lift30.Incidence.ElekesStrong

/-!
# Linear direction budgets force a principal conic in general position
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift


open Rank Literal Wiring.Sectors

theorem recovery : Recovery := fun h => h.recover

theorem linear_chief : LinearChief := recovery.linear

theorem principal_conic (D : ℕ) (hd : 2 ≤ D) :
    ∃ N : ℕ, ∀ P : Finset ℂ, NoThreeCollinear P → N ≤ P.card →
      (slopes P).card ≤ D*P.card →
      ∃ X ⊆ P, OnConic X ∧ P.card ≤ X.card + 2*(D-1) ∧
        ∀ Y ⊆ P, OnConic Y → 2*D+2 < Y.card → Y ⊆ X := by
  obtain ⟨N,hN⟩ := linear_chief D hd
  refine ⟨N,fun P hg hn hm => hN P (no_three_iff.mp hg) hn ?_⟩
  rwa [card_slopes] at hm

/-- The absolute gap seven, independent of the direction-to-size ratio. -/
theorem seven_directions :
    ∃ N : ℕ, ∀ P : Finset ℂ, NoThreeCollinear P → N ≤ P.card →
      (slopes P).card + 7 ≤ 2*P.card →
      ∃ T : ℂ ≃ᵃ[ℝ] ℂ, ∀ p ∈ P, T p = 0 ∨ ‖T p‖ = 1 :=
  linear_chief.seven_literal

/-- Six on a conic, with no general-position hypothesis. -/
theorem elekes {C : ℝ} (hc : 0 < C) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card →
      ((slopes P).card : ℝ) ≤ C*P.card →
      ∃ X ⊆ P, X.card = 6 ∧
        (∃ a b c d e f : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
          ∀ z ∈ X, a*z.re^2+b*z.re*z.im+c*z.im^2+d*z.re+e*z.im+f = 0) ∧
        (NoThreeCollinear X ∨ ParallelPair X) :=
  linear_chief.six_strong hc

end Directions.BandGap.Lift
