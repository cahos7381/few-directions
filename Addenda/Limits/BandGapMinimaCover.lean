module

public import Addenda.Limits.BandGapMinimaDensity

/-!
# A Borel family of finite-length sets carrying the restriction to all minima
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


/-- A Borel hull does not increase Hausdorff length. -/
def upperDensityBorel (μ : Measure ℂ) (n : ℕ) : Set ℂ :=
  toMeasurable (μH[1] : Measure ℂ) (heavySites μ n)

theorem upper_borel_measurable (μ : Measure ℂ) (n : ℕ) :
    MeasurableSet (upperDensityBorel μ n) := by
  exact measurableSet_toMeasurable _ _

theorem upper_borel_length (μ : Measure ℂ) [IsFiniteMeasure μ] (n : ℕ) :
    μH[1] (upperDensityBorel μ n) ≤ 2 * (n : ℝ≥0∞) * μ (upperDensityBorel μ n) := by
  have h := heavy_length μ (Nat.cast_nonneg n)
  rw [ENNReal.ofReal_natCast] at h
  rw [upperDensityBorel,measure_toMeasurable]
  exact h.trans (mul_le_mul_right (measure_mono (subset_toMeasurable _ _)) _)

theorem upper_borel_finite (μ : Measure ℂ) [IsFiniteMeasure μ] (n : ℕ) :
    μH[1] (upperDensityBorel μ n) ≠ ⊤ := by
  rw [upperDensityBorel,measure_toMeasurable]
  exact heavy_finite μ n

theorem upper_borel_cover (h : ¬ZeroLineDensity μ p) :
    p ∈ ⋃ n, upperDensityBorel μ n := by
  by_contra hh
  exact h (zero_of_light fun n hn =>
    hh (Set.mem_iUnion.mpr ⟨n,subset_toMeasurable _ _ hn⟩))

theorem global_minima_cover [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) :
    μ ({p : ℂ | globalMinimum μ p} \ ⋃ n, upperDensityBorel μ n) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [global_minima_density hk hμ] with p hp h
  exact h.2 (upper_borel_cover (hp h.1))

theorem global_minima_carried [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) :
    LengthCarried (μ.restrict {p : ℂ | globalMinimum μ p}) := by
  refine ⟨upperDensityBorel μ,upper_borel_finite μ,?_⟩
  rw [Measure.restrict_apply' (global_minima_measurable μ),Set.inter_comm]
  exact global_minima_cover hk hμ

end BandGap

end Directions
