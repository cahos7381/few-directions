module

public import Directions.Rigidity.TideCarried

/-!
# The sharp rigidity theorem for planar point sets with few directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MeasureTheory BandGap

theorem jamison_length_at_equilibrium {K : Set ℂ} {ν : Measure ℂ} {e : ℝ}
    [IsProbabilityMeasure ν] (hk : IsCompact K) (h : Mantle.Disc.Equilibrium K ν e) :
    LengthCarried ν :=
  Wolff.equilibrium_length hk h

theorem jamison_wolff : DeltaLength.Wolff :=
  Wolff.length_principle

theorem jamison_plane_levels : PlanePrinciple :=
  jamison_plane_of_wolff jamison_wolff

theorem jamison_clear_levels : Mast.LevelPrinciple :=
  jamison_levels_of_wolff jamison_wolff

theorem jamison_no_escape : ¬ RimSpectrum.Escape :=
  jamison_no_escape_of_wolff jamison_wolff

theorem jamison_uniform_classification :
    ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, RimSpectrum.Conclusions η N :=
  jamison_full_of_wolff jamison_wolff

theorem jamison_uniform_chief :
    ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card:ℝ) ≤ (3/2+η)*P.card → Wiring.Sectors.Chief P 2 :=
  jamison_chief_of_wolff jamison_wolff

/-- All sufficiently large general-position sets below the strict three-halves
    threshold are contained in an affine image of a regular polygon, with as
    many vertices as the number of undirected directions. -/
theorem jamison_sharp_rigidity : ∃ N : ℕ, ∀ P : Finset ℂ, General P →
    N ≤ P.card → 2*(lines P).card+3 < 3*P.card →
    ∃ L : PlaneMap, P.image L ⊆ roots (lines P).card :=
  jamison_sharp_of_wolff jamison_wolff

/-- The strict result together with arbitrarily large counterexamples at equality. -/
theorem jamison_sharp_threshold :
    (∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      2*(lines P).card+3 < 3*P.card → ∃ L : PlaneMap, P.image L ⊆ roots (lines P).card) ∧
    (∀ N : ℕ, ∃ P : Finset ℂ, N ≤ P.card ∧ General P ∧ SingleInterior P 0 ∧
      2*(lines P).card+3 = 3*P.card ∧ ¬ ∃ L : PlaneMap, P.image L ⊆ roots (lines P).card) :=
  jamison_sharp_threshold_of_wolff jamison_wolff

end Directions
