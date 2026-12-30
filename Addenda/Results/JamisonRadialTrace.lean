module

public import Directions.Reduction.Trace27Weight

/-!
# The central slice contradiction before any change of scale or origin
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MeasureTheory Set Slab Trace
variable {γ ρ : Measure ℝ} {k L : ℝ} {a : NNReal}

/-- Balancing the two half-lines only needs a median with zero point mass. -/
theorem jamison_median_balance [IsFiniteMeasure γ] (hz : γ {0} = 0)
    (hm : MinAtZero γ) :
    mass (γ.restrict (Ioi 0)) = mass (γ.restrict (Iio 0)) :=
  median_balance hz hm

/-- The edge bound follows already from half-mass tests on rational intervals. -/
theorem jamison_local_cap [IsFiniteMeasure γ] (hi : Integrable (fun z : ℝ => z) γ)
    (h : ∀ c d : ℚ, c < d → PassAt L γ (γ.restrict (Ioo (c : ℝ) d)) 0
      (mass (γ.restrict (Ioo (c : ℝ) d)) / 2)) :
    ∀ᵐ x ∂γ, value γ x ≤ L :=
  cap_of_local_tests hi h

/-- The open-interval tests fail on each realization of scale at least one. -/
theorem jamison_central_multiple [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hd : 0 < radius γ) (hm : MinAtZero γ)
    (hl : L ≤ 3 / 2 * radius γ) (ha : 1 ≤ (a : ℝ)) :
    ¬IntervalTests L (a • γ) :=
  no_multiple_tests hd hm hl ha

/-- This applies to the inverse-radius conditional law before normalization. -/
theorem jamison_radial_trace [IsProbabilityMeasure ρ] [NullSingletonClass (radial k ρ)]
    (hz : ρ {0} = 0) (hi : Integrable (fun x : ℝ => |x|⁻¹) ρ)
    (hk : 0 < k) (hm : MinAtZero (radial k ρ))
    (hl : L ≤ 3 / 2 * k) (ha : 1 ≤ (a : ℝ)) :
    ¬IntervalTests L (a • radial k ρ) :=
  radial_contradiction hz hi hk hm hl ha

end Directions
