/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.BelowCorollary
public import Lift30.Thresholds.DropPair

/-!
# Actual deletion at the second jump and the order at every jump
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift


open Arithmetic Arithmetic.Stair Literal

/-- The subset belongs to the original configuration, with no coordinate change. -/
theorem delete_at_five_thirds {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (P : Finset ℂ) (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K],
      NoThreeCollinear P → (∀ p ∈ P, p.re ∈ K ∧ p.im ∈ K) → N ≤ P.card →
      3*(slopes P).card ≤ 5*P.card →
      Real.log (Real.log P.card) /
        (Real.exp (-Real.eulerMascheroniConstant) / 2 * P.card) *
          Module.finrank ℚ K ≤ 1/2 - ε →
      ∃ h : ℕ, P.card = 3*h ∧ (slopes P).card = 5*h ∧ Even h ∧
        2*Module.finrank ℚ K = h.totient ∧
        ∃ A ⊆ P, A.card = 2*h ∧ (slopes A).card ≤ 3*h := by
  obtain ⟨N,hN⟩ := Drop.second exclude hε
  refine ⟨N,?_⟩
  intro P K _ hg hp hn hm hd
  rw [card_slopes] at hm
  have he : ((lines P).card:ℝ) ≤ 5/3*P.card := by
    have hj : 3*((lines P).card:ℝ) ≤ 5*P.card := by exact_mod_cast hm
    linarith
  obtain ⟨h,hs,hl,ho,hf,A,hA,ha,hb⟩ :=
    hN P K (no_three_iff.mp hg) (of_coordinates hp) hn he hd
  exact ⟨h,hs,(card_slopes P).trans hl,ho,hf,A,hA,ha,(card_slopes A).trans_le hb⟩

theorem full_layers {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (P : Finset ℂ) (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K],
      General P → Over K P → N ≤ P.card →
      ((lines P).card:ℝ) ≤ edge (k+1)*P.card →
      Drop.height P.card (Module.finrank ℚ K) ≤ 1/(k:ℝ) - ε →
      ∃ t F, Drop.Full P K (k+1) t F :=
  Drop.full exclude hk hε

end Directions.BandGap.Lift
