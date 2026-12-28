module

public import Directions.Rigidity.BandGapLengthSigma
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Hausdorff length of all sets seen by the point law
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ξ : Measure ℂ} {S T : Set ℂ} {p : ℂ} {C u r : ℝ}


theorem hausdorff_dominates : LengthDominates (μH[1] : Measure ℂ) := by
  intro ν r hr h
  exact Measure.le_hausdorffMeasure 1 ν r hr (by simpa only [ENNReal.rpow_one] using h)

theorem hausdorff_top [IsFiniteMeasure μ] [NullSingletonClass μ]
    (h : ∀ᵐ p ∂μ, ZeroLineDensity μ p) (hp : μ S ≠ 0) : μH[1] S = ⊤ := by
  exact positive_infinite_length h hausdorff_dominates hp

theorem hausdorff_sigma_null [IsFiniteMeasure μ] [NullSingletonClass μ]
    (h : ∀ᵐ p ∂μ, ZeroLineDensity μ p)
    [SigmaFinite ((μH[1] : Measure ℂ).restrict S)] : μ S = 0 := by
  exact sigma_finite_length_null h hausdorff_dominates

theorem hausdorff_cover_null [IsFiniteMeasure μ] [NullSingletonClass μ]
    (h : ∀ᵐ p ∂μ, ZeroLineDensity μ p)
    {ι : Type*} [Countable ι] {A : ι → Set ℂ} (hc : S ⊆ ⋃ i, A i)
    (ha : ∀ i, μH[1] (A i) ≠ ⊤) : μ S = 0 := by
  exact countable_length_null h hausdorff_dominates hc ha

end BandGap

end Directions
