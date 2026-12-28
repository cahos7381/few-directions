module

public import Directions.Rigidity.BandGapCauchyLimit

/-!
# Quantitative Cauchy control and vanishing principal value at light equilibrium points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

open BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {z w h a b : ℂ} {r s R A B C D δ ε : ℝ}

theorem jamison_band_cauchy_tail [IsFiniteMeasure μ] (h : lightUntil μ z A R)
    (hA : 0 ≤ A) (hR : 0 < R) (hr : 0 < r) :
    quadraticTail μ z r ≤ 4*A*r + μ.real Set.univ*(2*r/R)^2 :=
  light_tail h hA hR hr

theorem jamison_band_cauchy_increment [IsFiniteMeasure μ] (hr : 0 < r) (hh : ‖h‖ ≤ r)
    (hz : LogRegular μ z) (hz' : LogRegular μ (z+h)) :
    planeLog μ (z+h) - planeLog μ z ≤ (∫ w, ringLog z (2*r) w ∂μ) +
      (h * truncatedCauchy μ z r).re + quadraticTail μ z r :=
  potential_increment_bound hr hh hz hz'

theorem jamison_band_cauchy_density [IsFiniteMeasure μ] (hr : 0 < r) (hR : 2*r ≤ R)
    (hA : 0 ≤ A) (hl : lightUntil μ z A R)
    (hz : ∀ x : ℂ, LogRegular μ x) (hmin : ∀ x : ℂ, planeLog μ z ≤ planeLog μ x) :
    ‖truncatedCauchy μ z r‖ ≤ 6*A + (4 * μ.real Set.univ / R^2) * r :=
  cauchy_density_bound hr hR hA hl hz hmin

theorem jamison_band_cauchy_zero [IsFiniteMeasure μ] (h : ZeroLineDensity μ z)
    (hz : ∀ x : ℂ, LogRegular μ x) (hmin : ∀ x : ℂ, planeLog μ z ≤ planeLog μ x) :
    Tendsto (truncatedCauchy μ z) (𝓝[>] 0) (𝓝 0) :=
  cauchy_tends_zero h hz hmin

end Directions
