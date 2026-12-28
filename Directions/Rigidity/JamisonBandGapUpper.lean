module

public import Directions.Rigidity.BandGapUpperTransfer

/-!
# Upper density, length support and vanishing principal values
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

open BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {z w h a b : ℂ} {r s R A B C D δ ε : ℝ}


variable {S T : Set ℂ} {n : ℕ}

theorem jamison_band_upper_length (μ : Measure ℂ) [IsFiniteMeasure μ] (hA : 0 ≤ A) :
    μH[1] (heavySites μ A) ≤ 2 * ENNReal.ofReal A * μ (heavySites μ A) :=
  heavy_length μ hA

theorem jamison_band_upper_zero (h : LengthDiffuse μ) (ν : Measure ℂ) [IsFiniteMeasure ν] :
    ∀ᵐ z ∂μ, ZeroLineDensity ν z :=
  density_zero_ae h ν

theorem jamison_band_upper_carried (μ : Measure ℂ) [IsFiniteMeasure μ]
    (h : ∀ᵐ z ∂μ, ¬ZeroLineDensity μ z) : LengthCarried μ :=
  carried_of_positive_density μ h

theorem jamison_band_upper_cauchy (h : LengthDiffuse μ) (ν : Measure ℂ) [IsFiniteMeasure ν]
    (hr : ∀ x : ℂ, LogRegular ν x) :
    ∀ᵐ z ∂μ, (∀ x : ℂ, planeLog ν z ≤ planeLog ν x) →
      Tendsto (truncatedCauchy ν z) (𝓝[>] 0) (𝓝 0) :=
  vanishing_principal_value h ν hr

end Directions
