module

public import Directions.Rigidity.BandGapVariableSmall

/-!
# Uniform control of the quartic regularized Cauchy field
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

open BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {z w h a b x y p : ℂ} {r R A B C D δ ε d : ℝ}
variable {E : Set ℂ}

theorem jamison_band_variable_compare (μ : Measure ℂ) [IsFiniteMeasure μ] (he : 0 < ε) (hp : p ∈ E)
    (hx : ‖x-p‖ ≤ d) (hd : d = softScale ε E x) :
    d * ‖softGradient μ ε E x - truncatedCauchy μ p (2*d)‖ ≤
      6 * quadraticTail μ p (2*d) :=
  gradient_compare μ he hp hx hd

theorem jamison_band_variable_bound [IsFiniteMeasure μ] (hc : IsClosed E) (hn : E.Nonempty)
    (hl : uniformLight μ E) (hz : ∀ z : ℂ, LogRegular μ z)
    (hm : ∀ p ∈ E, ∀ z : ℂ, planeLog μ p ≤ planeLog μ z) :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ∀ x : ℂ, ‖softGradient μ ε E x‖ ≤ B :=
  soft_uniform_bound hc hn hl hz hm

theorem jamison_band_variable_near [IsFiniteMeasure μ] (hc : IsClosed E) (hn : E.Nonempty)
    (hl : uniformLight μ E) (hz : ∀ z : ℂ, LogRegular μ z)
    (hm : ∀ p ∈ E, ∀ z : ℂ, planeLog μ p ≤ planeLog μ z) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ ε : ℝ, 0 < ε → ε ≤ D →
      ∀ x : ℂ, infDist x E ≤ D → ‖softGradient μ ε E x‖ < δ :=
  soft_small_neighborhood hc hn hl hz hm hδ

theorem jamison_band_variable_small [IsFiniteMeasure μ] (hc : IsClosed E) (hn : E.Nonempty)
    (hl : uniformLight μ E) (hz : ∀ z : ℂ, LogRegular μ z)
    (hm : ∀ p ∈ E, ∀ z : ℂ, planeLog μ p ≤ planeLog μ z) (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x : ℂ, infDist x E ≤ ε → ‖softGradient μ ε E x‖ < δ :=
  soft_uniform_small hc hn hl hz hm hδ

end Directions
