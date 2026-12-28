module

public import Directions.Rigidity.BandGapLengthInfinite

/-!
# No set of sigma-finite length can carry mass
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


theorem sigma_finite_length_null [IsFiniteMeasure μ] [NullSingletonClass μ]
    (h : ∀ᵐ p ∂μ, ZeroLineDensity μ p) (hξ : LengthDominates ξ)
    [SigmaFinite (ξ.restrict S)] : μ S = 0 := by
  let T := spanningSets (ξ.restrict S)
  have he : (⋃ n, T n ∩ S) = S := by
    rw [← Set.iUnion_inter,iUnion_spanningSets,Set.univ_inter]
  rw [← he]
  apply measure_iUnion_null
  intro n
  have ht : ξ (T n ∩ S) ≠ ⊤ := by
    rw [← Measure.restrict_apply (measurableSet_spanningSets _ n)]
    exact (measure_spanningSets_lt_top _ n).ne
  exact of_not_not fun hp => ht (positive_infinite_length h hξ hp)

theorem countable_length_null [IsFiniteMeasure μ] [NullSingletonClass μ]
    (h : ∀ᵐ p ∂μ, ZeroLineDensity μ p) (hξ : LengthDominates ξ)
    {ι : Type*} [Countable ι] {A : ι → Set ℂ} (hc : S ⊆ ⋃ i, A i)
    (ha : ∀ i, ξ (A i) ≠ ⊤) : μ S = 0 := by
  apply measure_mono_null hc
  apply measure_iUnion_null
  intro i
  exact of_not_not fun hp => ha i (positive_infinite_length h hξ hp)

end BandGap

end Directions
