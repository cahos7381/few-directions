/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticUniversal
public import Lift30.Thresholds.Spectrum

/-!
# The unconditional inverse theorem over arbitrary real fields
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal


theorem universal_verified :
    ∃ C N : ℕ, 1≤C ∧ ∀ (K : IntermediateField ℚ ℝ) (P : Finset ℂ) s, N≤P.card →
      (General P ∧ Over K P ∧ (lines P).card+s=2*P.card ↔ Catalogue K C P s) :=
  universal five

theorem unrestricted_verified :
    ∃ C N : ℕ, 1≤C ∧ ∀ (P : Finset ℂ) s, N≤P.card →
      (General P ∧ (lines P).card+s=2*P.card ↔ Catalogue ⊤ C P s) := by
  obtain ⟨C,N,hC,hN⟩ := universal_verified
  refine ⟨C,N,hC,?_⟩
  intro P s hn
  rw [←hN ⊤ P s hn]
  have h : Over ⊤ P := of_coordinates (by simp [PointOver])
  simp only [h,true_and]

end Directions.BandGap.Lift.Drop.Gram.Window
