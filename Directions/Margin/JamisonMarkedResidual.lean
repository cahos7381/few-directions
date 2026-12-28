module

public import Directions.Margin.Sift28ScreenDensity
public import Directions.Margin.Sift28Proportion

/-!
# The marked-density inequality and a power-controlled residual at 1.502
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open BandGap BandGap.Sift Trace Trace.SampleScreen
open MeasureTheory Filter Wiring Wiring.Sectors
open scoped Classical Topology ENNReal
variable {P A Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {δ : ℕ → ℝ}
variable {B c D C α : ℝ}


theorem jamison_marked_proportion [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {a : ℝ} (ha : 0 < a) (hc : 3/2 ≤ c) (hs : Tendsto (fun i => (P i).card) atTop atTop)
    (hg : ∀ i, General (P i)) (hb : ∀ i, ∀ x ∈ P i, ‖x‖ ≤ B)
    (hm : ∀ i, ((lines (P i)).card:ℝ) ≤ c * (P i).card)
    (he : EmpiricalLimit P μ) (hl : ∀ p d, μ (rayLine p d) = 0)
    (hn : NoReconstruction μ)
    (hsub : ∀ i, A i ⊆ P i) (hp : ∀ i, 0 < (A i).card)
    (hmany : ∀ i, a*(P i).card ≤ ((A i).card:ℝ))
    (hd : ∀ i, 0 ≤ δ i) (ht : Tendsto δ atTop (𝓝 0))
    (hw : ∀ i, Grouped (P i) (A i) (δ i)) : a ≤ 3*(2*c-3) :=
  marked_proportion ha hc hs hg hb hm he hl hn hsub hp hmany hd ht hw

theorem jamison_retained_reduction
    (h : ∀ N : ℕ, ∃ S : Finset ℂ, N ≤ S.card ∧ General S ∧
      ((lines S).card : ℝ) ≤ 1.502 * S.card ∧ ¬ Chief S 2) :
    ∃ (Q : ℕ → Finset ℂ) (ν : Measure ℂ) (C α : ℝ), Retained Q ν C α :=
  residual_reduction h

theorem jamison_retained_density [IsFiniteMeasure Λ] (h : Retained Q μ C α) (hl : DirectionLimit Q Λ)
    (hu : ∀ᵐ d ∂Λ, ‖d‖ = 1) :
    (∀ᵐ p ∂μ, ZeroLineDensity μ p) ∧ ∃ γ : Measure ℝ, IsFiniteMeasure γ ∧
      γ ≪ volume ∧ γ ≤ chartLaw Λ ∧ ObservationBound (centered μ 0) γ :=
  retained_density h hl hu

theorem jamison_retained_screen [IsFiniteMeasure Λ] (h : Retained Q μ C α)
    (hl : DirectionLimit Q Λ) (o : ℂ) : PlaneScreen (centered μ o) (chartLaw Λ) :=
  retained_screen h hl o

end Directions
