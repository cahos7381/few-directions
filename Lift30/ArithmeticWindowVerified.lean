/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticWindowExact
public import Lift30.Thresholds.ThirdCoordinates
public import Lift30.Thresholds.Spectrum

/-!
# The unconditional seven-layer test and its lattice form
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal
open Three


theorem exact_verified :
    ∃ N, ∀ (K : IntermediateField ℚ ℝ) t (P : Finset ℂ) s, OrderBound K t →
      N≤P.card → 3*t+19≤P.card →
      (General P ∧ Over K P ∧ (lines P).card+s=2*P.card ↔ Classified K P s) :=
  exact_all five

theorem fixed_verified :
    ∃ N, ∀ (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] (P : Finset ℂ) s,
      N≤P.card → 3*periodBound K+19≤P.card →
      (General P ∧ Over K P ∧ (lines P).card+s=2*P.card ↔ Classified K P s) := by
  obtain ⟨N,hN⟩ := exact_verified
  exact ⟨N,fun K _ P s => hN K _ P s (fun _ ha => ha.le_periodBound)⟩

theorem budget_verified :
    ∃ N, ∀ d (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K], Module.finrank ℚ K≤d →
      ∀ (P : Finset ℂ) s, N≤P.card → 3*cap d+19≤P.card →
        (General P ∧ Over K P ∧ (lines P).card+s=2*P.card ↔ Classified K P s) := by
  obtain ⟨N,hN⟩ := exact_verified
  exact ⟨N,fun _ K _ hk P s => hN K _ P s (fun _ ha => (admissible_eligible hk ha).le_cap)⟩

theorem lattice_verified :
    ∃ N, ∀ (P : Finset ℂ) s, N≤P.card →
      ((∃ F : PlaneMap, General (P.image F) ∧ IntegerPoints (P.image F) ∧
        (lines (P.image F)).card+s=2*P.card) ↔ Classified ⊥ P s) := by
  obtain ⟨N,hN⟩ := exact_verified
  refine ⟨max N 37,?_⟩
  intro P s hn
  rw [←hN ⊥ _ P s rat_bound (by omega) (by omega)]
  constructor
  · rintro ⟨F,hg,hp,he⟩
    have hc := hg.image_affine F.symm
    rw [image_affine_symm] at hc
    exact ⟨hc,(integer_frame hc (by omega)).mpr ⟨F,hp⟩,by rwa [card_lines_affine] at he⟩
  rintro ⟨hg,hp,he⟩
  obtain ⟨F,hF⟩ := (integer_frame hg (by omega)).mp hp
  exact ⟨F,hg.image_affine F,hF,by rwa [card_lines_affine]⟩

end Directions.BandGap.Lift.Drop.Gram.Window
