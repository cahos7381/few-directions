/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Background.Orders.Corona28Fold
public import Lift30.Background.Orders.Corona28Period
public import Directions.Arithmetic.Arithmetic28Applications

/-!
# Uniform consequences of the principal conic theorem below two
-/

@[expose] public section
noncomputable section

open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Projection

open Wiring Wiring.Sectors

/-- The input used by all the field-degree arguments at a fixed ratio. -/
def Exclusion : Prop := ∀ c : ℝ, c < 2 →
    ∃ N : ℕ, ∀ A : Finset ℂ, General A → N ≤ A.card →
      ((lines A).card:ℝ) ≤ c * A.card → Chief A 2

variable {c : ℝ}

theorem Exclusion.chief (h : Exclusion) (hc : c < 2) :
    ∃ N : ℕ, ∀ A : Finset ℂ, General A → N ≤ A.card →
      ((lines A).card:ℝ) ≤ c * A.card → Chief A 2 := by
  exact h c hc

theorem Exclusion.margin (h : Exclusion) (hc : c < 2) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ A : Finset ℂ, General A → N ≤ A.card →
      ((lines A).card:ℝ) ≤ (c+η)*A.card → Chief A 2 :=
  ⟨(2-c)/2,by linarith,h.chief (by linarith)⟩

theorem seven (hc : c < 2) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → (m:ℝ) ≤ c*n → m + 7 ≤ 2*n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (7/(2-c))
  refine ⟨N,?_⟩
  intro n m hn hm
  have he := (div_lt_iff₀ (by linarith : 0 < 2-c)).mp (hN.trans_le (Nat.cast_le.mpr hn))
  exact_mod_cast (show (m:ℝ) + 7 ≤ 2*n by linarith)

theorem Exclusion.ellipse (h : Exclusion) (hc : c < 2) :
    ∃ N : ℕ, ∀ A : Finset ℂ, General A → N ≤ A.card →
      ((lines A).card:ℝ) ≤ c * A.card → EllipseOrCentre A := by
  obtain ⟨K,hK⟩ := seven hc
  obtain ⟨M,hM⟩ := h.chief hc
  refine ⟨max 55002 (max K M),?_⟩
  intro A hg hn hm
  have hs := hK _ _ (by omega) hm
  exact seven_of_alternatives hg hs (Arithmetic.near_alternatives hg (by omega)
    (hM A hg (by omega) hm) (by omega))

end Directions.BandGap.Lift.Rank.Projection

