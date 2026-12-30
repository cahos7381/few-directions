module

public import Addenda.Limits.TraceContactComparison

/-!
# Principal values at first-order contact and the positive-part reduction to local minima
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open BandGap
open MeasureTheory Filter Metric
open scoped Topology ENNReal Classical
variable {μ ν ξ η : Measure ℂ} {z x h a b : ℂ} {r s R A B C D δ ε : ℝ}
    {S T : Set ℂ} {F G : ℂ → ℂ} {L : ℂ × ℂ → ℂ}

theorem jamison_slope_principal [IsFiniteMeasure μ] (hs : lowerSlope μ z a)
    (hd : ZeroLineDensity μ z) :
    Tendsto (truncatedCauchy μ z) (𝓝[>] 0) (𝓝 a) :=
  slope_principal hs hd

theorem jamison_slope_polar_null (μ : Measure ℂ) [IsFiniteMeasure μ] (L : ℂ × ℂ → ℂ)
    (hs : MeasurableSet T) (hp : logPolar T) :
    μ {p | ZeroLineDensity μ p ∧ ∃ a, lowerSlope μ p a ∧ (p,a) ∈ properTraceImage L T} = 0 :=
  slope_polar_null μ L hs hp

theorem jamison_slope_polar_carried (μ : Measure ℂ) [IsFiniteMeasure μ] (L : ℂ × ℂ → ℂ)
    (hs : MeasurableSet T) (hp : logPolar T) :
    LengthCarried (μ.restrict {p | ∃ a, lowerSlope μ p a ∧ (p,a) ∈ properTraceImage L T}) :=
  slope_polar_carried μ L hs hp

theorem jamison_local_minima_trace [IsFiniteMeasure μ] (hm : z ∈ minimumSites μ F)
    (hd : ZeroLineDensity μ z) :
    Tendsto (truncatedCauchy μ z) (𝓝[>] 0) (𝓝 (deriv F z)) :=
  local_minima_trace hm hd

theorem jamison_local_minima_carried (μ : Measure ℂ) [IsFiniteMeasure μ] (F : ℂ → ℂ) :
    LengthCarried (μ.restrict (minimumSites μ F)) :=
  local_minima_carried μ F

theorem jamison_length_of_lower_contact [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (hw : ξ ≤ μ) (h : ∀ᵐ z ∂ξ, LogRegular μ z ∧ z ∈ minimumSites η G ∧
      ∃ F C, AnalyticAt ℂ F z ∧ 0 ≤ C ∧ upperContact μ η F C z) :
    LengthCarried ξ :=
  length_of_lower_contact hw h

theorem jamison_positive_part_carried {U : Set ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (hm : levelMajorant μ η F G C U) (hu : IsOpen U) (hs : MeasurableSet S)
    (he : ∀ z ∈ S, z ∈ U ∧ LogRegular μ z ∧ planeLog μ z - (F z).re = C) :
    LengthCarried (μ.restrict S) :=
  hm.carried hu hs he

theorem jamison_positive_part_zero {U : Set ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (hm : levelMajorant μ η F G C U) (hu : IsOpen U) (hs : MeasurableSet S)
    (he : ∀ z ∈ S, z ∈ U ∧ LogRegular μ z ∧ planeLog μ z - (F z).re = C)
    (hd : LengthDiffuse μ) : μ S = 0 :=
  hm.zero hu hs he hd

end Directions
