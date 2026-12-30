module

public import Directions.Rotation.Volterra27Atlas

/-!
# A common full-measure set for all moving intercepts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MeasureTheory Set Volterra Slab Trace Trace.Chord Trace.CutKernel
variable {ρ : Measure (ℝ × ℝ)} {γ Λ : Measure ℝ} {R s c L : ℝ}

theorem jamison_translated_median_bound [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hi : Integrable (fun z : ℝ => z) γ) (hm : 0 < mass γ)
    (hc : ∀ x, value γ c ≤ value γ x) (ht : IntervalTests L γ) :
    (69880/45961) * value γ c ≤ L :=
  Volterra.at_minimum hi hm hc ht

theorem jamison_simultaneous_slopes (Λ : Measure ℝ) [IsFiniteMeasure Λ] :
    ∀ᵐ s : ℝ, GoodSlope Λ s :=
  good_slope_ae Λ

theorem jamison_slope_velocity [IsFiniteMeasure ρ] [IsFiniteMeasure Λ]
    [IsFiniteMeasure γ] [NullSingletonClass γ] (h : GoodSlope Λ s)
    (hr : 0 ≤ R) (hp : HorizontalBound ρ R) (hw : PlaneScreen ρ Λ)
    (hv : ObservationBound ρ Λ) (hc : CutInput ρ Λ univ R)
    (ht : OrdinarySlice ρ s 0 γ) (hm : 0 < mass γ) :
    ∃ c : ℝ, (∀ x, value γ c ≤ value γ x) ∧
      (69880/45961) * value γ c ≤ lineDensity Λ s :=
  h.velocity hr hp hw hv hc ht hm

end Directions
