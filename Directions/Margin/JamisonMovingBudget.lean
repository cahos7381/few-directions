module

public import Directions.Margin.Breeze28Forms

/-!
# A single moving half-plane estimate suffices for an explicit 1.502 classification
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open BandGap BandGap.Breeze Trace.SampleScreen Kinetic MeasureTheory Wiring.Sectors RimSpectrum
open scoped Classical
variable {μ Λ : Measure ℂ} {Q : ℕ → Finset ℂ} {C α : ℝ}

theorem jamison_moving_setting (h : Sift.Retained Q μ C α) (hl : ArcLimit Q Λ)
    (hn : ∀ᵐ d ∂Λ, d ≠ -1) :
    ∃ γ : Measure ℝ, IsFiniteMeasure γ ∧ Setting (centered μ 0) (chartLaw Λ) γ 512 :=
  Breeze.setting h hl hn

theorem jamison_classification_of_principal {η : ℝ} (hη : 0 < η) (he' : η ≤ 1/10)
    {M : ℕ} (h : ∀ P : Finset ℂ, General P → M ≤ P.card →
      InBand η P.card (lines P).card → Chief P 2) :
    ∃ N : ℕ, Conclusions η N :=
  Breeze.of_principal hη he' h

theorem jamison_principal_of_budget (hb : Budget) :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card : ℝ) ≤ 1.502 * P.card → Chief P 2 :=
  Breeze.principal hb

theorem jamison_classification_of_budget (hb : Budget) : ∃ N : ℕ, Conclusions (1/500) N :=
  Breeze.forms hb

end Directions
