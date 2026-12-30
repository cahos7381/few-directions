module

public import Addenda.Limits.BandGapMinimaMain

/-!
# Logarithmic minima of arbitrary compactly supported finite planar measures
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

open BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {p z w : ℂ} {r R A c e : ℝ} {K E S : Set ℂ}

theorem jamison_band_minima_parts [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (p : ℂ) :
    extendedPlaneLog μ p = if negativeLogMass μ p = ⊤ then ⊥
      else ↑((positiveLogMass μ p).toReal - (negativeLogMass μ p).toReal) :=
  extended_plane_parts hk hμ p

theorem jamison_band_minima_regular [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hm : globalMinimum μ p) (ht : ZeroLineDensity μ p) :
    ∀ z, LogRegular μ z :=
  regular_of_thin_minimum hk hμ hm ht

theorem jamison_band_minima_cauchy [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hm : globalMinimum μ p) (ht : upperLinearDensity μ p = 0) :
    Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 0) :=
  global_minima_cauchy hk hμ hm ht

theorem jamison_band_minima_full [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) :
    (∀ᵐ p ∂μ, extendedPlaneLog μ p = (⨅ z, extendedPlaneLog μ z) →
       0 < upperLinearDensity μ p) ∧
    ∃ H : ℕ → Set ℂ, (∀ n, MeasurableSet (H n)) ∧
      (∀ n, μH[1] (H n) ≠ ⊤) ∧
      (∀ n, μH[1] (H n) ≤ 2 * (n : ℝ≥0∞) * μ (H n)) ∧
      μ ({p | extendedPlaneLog μ p = ⨅ z, extendedPlaneLog μ z} \ ⋃ n, H n) = 0 :=
  global_minima_full hk hμ

theorem jamison_band_minima_carried [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) :
    LengthCarried (μ.restrict {p : ℂ | globalMinimum μ p}) :=
  global_minima_carried hk hμ

theorem jamison_band_minima_level_carried [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hz : ∀ z, LogRegular μ z)
    (hf : ∀ z, e ≤ planeLog μ z) :
    LengthCarried (μ.restrict {p : ℂ | planeLog μ p = e}) :=
  global_level_carried hk hμ hz hf

theorem jamison_band_minima_real (hz : ∀ z, extendedPlaneLog μ z ≠ ⊥) :
    globalMinimum μ p ↔ IsMinOn (planeLog μ) Set.univ p :=
  finite_minima_iff_isMinOn hz

theorem jamison_band_minima_level (hz : ∀ z, extendedPlaneLog μ z ≠ ⊥)
    (hf : ∀ z, e ≤ planeLog μ z) (ha : ∃ z, planeLog μ z = e) :
    globalMinimum μ p ↔ planeLog μ p = e :=
  finite_minima_iff_level hz hf ha

end Directions
