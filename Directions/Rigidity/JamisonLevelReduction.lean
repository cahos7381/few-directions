module

public import Directions.Rigidity.MastSpectrum

/-!
# Sharp rigidity and the exact first failure spectrum from one level-set principle
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Filter MeasureTheory Set BandGap Mast Orchard
open scoped Topology
variable {Q : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {C α : ℝ}

theorem jamison_sharp_pencils (h : SharpCloud Q μ C α) (hd : AngularControl Q μ Λ)
    (hc : SurfaceClear μ) : Trace.LayerBridge.PencilsAtAllScales μ Λ :=
  all_scales h hd hc

theorem jamison_analytic_contradiction (h : SharpCloud Q μ C α)
    (hd : AngularControl Q μ Λ) (hc : SurfaceClear μ) : False :=
  Mast.impossible h hd hc

theorem jamison_affine_contradiction {φ : ℕ → ℕ} {V : ℕ → PlaneMap}
    (h : AffineCloud Q φ V μ C α)
    (hd : AngularControl (moved Q φ V) μ Λ) (hc : SurfaceClear μ) : False :=
  Mast.affine_impossible h hd hc

theorem jamison_no_escape_of_levels (hp : LevelPrinciple) : ¬ RimSpectrum.Escape :=
  no_escape hp

theorem jamison_full_of_levels (hp : LevelPrinciple) :
    ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, RimSpectrum.Conclusions η N :=
  classified hp

theorem jamison_sharp_of_levels (hp : LevelPrinciple) : ∃ N : ℕ, Jet.rigid_above N :=
  Mast.sharp hp

theorem jamison_chief_of_levels (hp : LevelPrinciple) :
    ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card:ℝ) ≤ (3/2+η)*P.card → Wiring.Sectors.Chief P 2 :=
  RimSpectrum.escape_iff.mp (no_escape hp)

end Directions
