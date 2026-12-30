module

public import Directions.Margin.Rank28Planar

/-!
# Universal rank colouring with correlation exactly minus one third
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MeasureTheory Set Rank28 Trace Trace.SampleScreen BandGap
variable {μ : Measure ℂ} [IsProbabilityMeasure μ] {σ : Measure ℝ} [IsFiniteMeasure σ]
variable {R t : ℝ}

theorem jamison_rank_cut (ht : t ∈ Icc (0:ℝ) 1) :
    ((primitive t-primitive 0)*conj (primitive 1-primitive t)).re = -(t*(1-t))/3 :=
  cut_product ht

theorem jamison_rank_colour :
    ∃ Z : ℝ → ℂ, Continuous Z ∧ (∀ t, ‖Z t‖ = 1) ∧
      ∀ μ : Measure ℝ, IsProbabilityMeasure μ → NullSingletonClass μ →
        Integrable id μ →
        (∫ x, ∫ y, |x-y| * (Z (μ.real (Iic x)) * conj (Z (μ.real (Iic y)))).re ∂μ ∂μ) =
          -(∫ x, ∫ y, |x-y| ∂μ ∂μ) / 3 :=
  exists_rank

theorem jamison_planar_colour (hr : 0 ≤ R) (hb : HorizontalBound (centered μ 0) R)
    (ho : ObservationBound (centered μ 0) σ) (ha : pairSlopes μ ≪ volume)
    (hn : NoReconstruction μ) :
    ∃ Z : ℂ × ℂ → ℂ, Measurable Z ∧ (∀ x, ‖Z x‖ = 1) ∧
      (∫ p, ∫ q, (Z (p,code (p-q)) * conj (Z (q,code (p-q)))).re ∂μ ∂μ) = -(1/3) :=
  exists_planar hr hb ho ha hn

end Directions
