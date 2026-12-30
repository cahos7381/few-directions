module

public import Directions.Margin.Sift27Finite

/-!
# Simultaneous deletion and direction grouping without an exceptional-pair hypothesis
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open BandGap BandGap.Sift
open scoped Classical

theorem jamison_sift_finite {a : ℕ} {B R δ : ℝ} (ha : 4 ≤ a) (hδ : 68 * (a:ℝ)⁻¹ ≤ δ)
    (hB : 1 ≤ B) (hR : 0 < R) (hR₁ : R ≤ 1) (hcut : (R/2)^2 ≤ (a:ℝ)⁻¹) :
    ∃ (C α : ℝ) (N : ℕ), 0 < C ∧ 0 < α ∧ ∀ P : Finset ℂ, General P → Isotropic P →
      N ≤ P.card → (lines P).card ≤ 2 * P.card →
      (∀ x ∈ P, ∀ y ∈ P, ‖x-y‖ ≤ B) → Thin P a R → ¬ Wiring.Sectors.Chief P 2 →
      ∃ A ⊆ P, Grouped P A δ ∧ Power P A C α :=
  BandGap.Sift.finite ha hδ hB hR hR₁ hcut

end Directions
