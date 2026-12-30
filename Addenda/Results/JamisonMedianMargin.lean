module

public import Directions.Rotation.Volterra27Median

/-!
# An explicit lower bound for the angular budget in the interval tests
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MeasureTheory Volterra Slab Trace
variable {γ : Measure ℝ} {L : ℝ}

theorem jamison_median_bound_exact [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hd : 0 < radius γ) (hm : MinAtZero γ)
    (hv : ∀ᵐ x ∂γ, value γ x ≤ L) (ht : TailTests L γ) :
    (69880/45961) * radius γ ≤ L :=
  Volterra.median_bound_exact hd hm hv ht

theorem jamison_median_margin [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hd : 0 < radius γ) (hm : MinAtZero γ)
    (hv : ∀ᵐ x ∂γ, value γ x ≤ L) (ht : TailTests L γ) :
    (3801/2500) * radius γ < L :=
  Volterra.median_bound hd hm hv ht

theorem jamison_interval_margin [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hd : 0 < radius γ) (hm : MinAtZero γ) (ht : IntervalTests L γ) :
    (69880/45961) * radius γ ≤ L :=
  Volterra.interval_bound hd hm ht

end Directions
