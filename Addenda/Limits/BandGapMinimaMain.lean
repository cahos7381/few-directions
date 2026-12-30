module

public import Addenda.Limits.BandGapMinimaParts

/-!
# Positive upper density and a finite-length Borel cover of the genuine minimum set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {p z w : ℂ} {r R A c e : ℝ} {K E S : Set ℂ}


theorem global_minima_cauchy [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hm : globalMinimum μ p) (ht : upperLinearDensity μ p = 0) :
    Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 0) := by
  have hd : ZeroLineDensity μ p := by
    by_contra h
    exact (upper_density_pos_iff.mpr h).ne' ht
  have hz := regular_of_thin_minimum hk hμ hm hd
  exact cauchy_tends_zero hd hz ((minimum_iff_plane hz).mp hm)

theorem global_minima_full [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) :
    (∀ᵐ p ∂μ, extendedPlaneLog μ p = (⨅ z, extendedPlaneLog μ z) →
       0 < upperLinearDensity μ p) ∧
    ∃ H : ℕ → Set ℂ, (∀ n, MeasurableSet (H n)) ∧
      (∀ n, μH[1] (H n) ≠ ⊤) ∧
      (∀ n, μH[1] (H n) ≤ 2 * (n : ℝ≥0∞) * μ (H n)) ∧
      μ ({p | extendedPlaneLog μ p = ⨅ z, extendedPlaneLog μ z} \ ⋃ n, H n) = 0 := by
  simp only [← minimum_iff_extended_inf]
  exact ⟨global_minima_upper hk hμ,upperDensityBorel μ,upper_borel_measurable μ,
    upper_borel_finite μ,upper_borel_length μ,global_minima_cover hk hμ⟩

theorem finite_minima_iff_isMinOn (hz : ∀ z, extendedPlaneLog μ z ≠ ⊥) :
    globalMinimum μ p ↔ IsMinOn (planeLog μ) Set.univ p := by
  exact minimum_iff_isMinOn (fun z => extended_ne_bot.mp (hz z))

theorem finite_minima_iff_level (hz : ∀ z, extendedPlaneLog μ z ≠ ⊥)
    (hf : ∀ z, e ≤ planeLog μ z) (ha : ∃ z, planeLog μ z = e) :
    globalMinimum μ p ↔ planeLog μ p = e := by
  exact minimum_iff_level (fun z => extended_ne_bot.mp (hz z)) hf ha

end BandGap

end Directions
