module

public import Directions.Reduction.BandGapAtomPure

/-!
# Point masses, lines, secants and the full normalized endpoint estimate
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {B : ℝ}

theorem atom_control (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (hg : ∀ i, Regular (P i)) (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hc : ∀ i, ¬ Chief (P i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) :
    NullSingletonClass μ ∧ NoReconstruction μ ∧ (∀ p d, μ (rayLine p d) = 0) ∧
      ∀ᵐ p ∂μ, p ∈ live μ ∧ TwoLimits (live μ) p := by
  have hnul := limit_no_atoms hl hp hn hdiam hg hsize hc hm
  have hm' : ∀ᶠ i in atTop, (lines (P i)).card ≤ 2*(P i).card := by
    filter_upwards [hm (1/2) (by norm_num)] with i hi
    norm_num at hi
    exact_mod_cast hi
  have ho := no_reconstruction hl hp hn hdiam hg hsize hm' hc
  have hb : ∀ᵐ z ∂μ, ‖z‖ ≤ B :=
    (live_ae μ).mono fun z hz => support_diameter hl hn hdiam hz
  obtain ⟨h₀, h₂⟩ := isotropic_limit hl hn
  exact ⟨hnul, ho, line_null ho hb h₀ h₂, two_limits_ae hl hn hdiam ho⟩

theorem atom_power (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (hg : ∀ i, Regular (P i)) (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hc : ∀ i, ¬ Chief (P i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ᶠ i in atTop, ∀ z : ℂ, ∀ r : ℝ, 0 ≤ r →
      (((P i).filter (fun p => ‖p-z‖ ≤ r)).card:ℝ) ≤
        max 1 (C * (P i).card * r^α) := by
  have := limit_no_atoms hl hp hn hdiam hg hsize hc hm
  exact prediction_power hl hp hn hdiam hg hsize hc hm

end BandGap

end Directions
