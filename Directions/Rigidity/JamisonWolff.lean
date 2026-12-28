module

public import Directions.Rigidity.DeltaLengthGreen
public import Directions.Conic.JamisonCompletion

/-!
# The sharp threshold and the first failure spectrum from Wolff's theorem
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open DeltaLength BandGap

theorem jamison_plane_of_wolff (hw : Wolff) : PlanePrinciple :=
  plane_of_wolff hw

theorem jamison_levels_of_wolff (hw : Wolff) : Mast.LevelPrinciple :=
  levels_of_wolff hw

theorem jamison_no_escape_of_wolff (hw : Wolff) : ¬ RimSpectrum.Escape :=
  jamison_no_escape_of_levels (levels_of_wolff hw)

theorem jamison_full_of_wolff (hw : Wolff) :
    ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, RimSpectrum.Conclusions η N :=
  jamison_full_of_levels (levels_of_wolff hw)

theorem jamison_chief_of_wolff (hw : Wolff) :
    ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card:ℝ) ≤ (3/2+η)*P.card → Wiring.Sectors.Chief P 2 :=
  jamison_chief_of_levels (levels_of_wolff hw)

theorem jamison_sharp_of_wolff (hw : Wolff) : ∃ N : ℕ, ∀ P : Finset ℂ, General P →
    N ≤ P.card → 2*(lines P).card+3 < 3*P.card → Jet.fits P :=
  jamison_sharp_of_levels (levels_of_wolff hw)

theorem jamison_sharp_threshold_of_wolff (hw : Wolff) :
    (∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      2*(lines P).card+3 < 3*P.card → ∃ L : PlaneMap, P.image L ⊆ roots (lines P).card) ∧
    (∀ N : ℕ, ∃ P : Finset ℂ, N ≤ P.card ∧ General P ∧ SingleInterior P 0 ∧
      2*(lines P).card+3 = 3*P.card ∧ ¬ ∃ L : PlaneMap, P.image L ⊆ roots (lines P).card) :=
  ⟨jamison_sharp_of_wolff hw, jamison_three_halves_examples⟩

end Directions
