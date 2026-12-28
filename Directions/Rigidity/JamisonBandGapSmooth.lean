module

public import Directions.Rigidity.BandGapSmoothPositive

/-!
# Smooth potentials from low-density minima of logarithmic potentials
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

open BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {z w h a b x y p : ℂ} {r R A B C D M δ ε d : ℝ}
variable {E : Set ℂ}

variable {K : Set ℂ}

theorem jamison_band_smooth_bound [IsFiniteMeasure μ] (hk : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (hc : IsClosed E) (hn : E.Nonempty) (hl : uniformLight μ E) (hz : ∀ z : ℂ, LogRegular μ z)
    (hm : ∀ p ∈ E, ∀ z : ℂ, planeLog μ p ≤ planeLog μ z) :
    ∃ M : ℝ, 0 < M ∧ ∀ ε : ℝ, 0 < ε →
      let U := softPotential μ (s ε E)
      (∀ z : ℂ, |Wolff.dx U z| ≤ M) ∧ (∀ z : ℂ, |Wolff.dy U z| ≤ M) :=
  smooth_uniform_bound hk hμ hc hn hl hz hm

theorem jamison_band_smooth_witness [IsFiniteMeasure μ] (hk : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (hc : IsClosed E) (hn : E.Nonempty) (hl : uniformLight μ E) (hz : ∀ z : ℂ, LogRegular μ z)
    (hm : ∀ p ∈ E, ∀ z : ℂ, planeLog μ p ≤ planeLog μ z)
    (hb : ∀ y ∈ E, ‖y‖ ≤ B) (hr : B < R) :
    ∃ M : ℝ, 0 < M ∧ ∀ δ : ℝ, 0 < δ → ∃ u : ℂ → ℝ, ContDiff ℝ 2 u ∧
      (∀ z : ℂ, 0 ≤ Wolff.lap u z) ∧
      (∀ z : ℂ, |Wolff.dx u z| ≤ M) ∧ (∀ z : ℂ, |Wolff.dy u z| ≤ M) ∧
      Integrable (Wolff.lap u) ∧ (∫ z, Wolff.lap u z) = 2 * diskArea * μ.real Set.univ ∧
      2 * diskArea * μ.real E ≤ ∫ z in Wolff.Q R ∩
        {z | |Wolff.dx u z| < δ ∧ |Wolff.dy u z| < δ}, Wolff.lap u z :=
  smooth_mass_witness hk hμ hc hn hl hz hm hb hr

theorem jamison_band_smooth_positive [IsFiniteMeasure μ] (hk : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (hc : IsCompact E) (hp : 0 < μ E) (hl : uniformLight μ E) (hz : ∀ z : ℂ, LogRegular μ z)
    (hm : ∀ p ∈ E, ∀ z : ℂ, planeLog μ p ≤ planeLog μ z) :
    ∃ R M a : ℝ, 0 < R ∧ 0 < M ∧ 0 < a ∧ ∀ δ : ℝ, 0 < δ →
      ∃ u : ℂ → ℝ, ContDiff ℝ 2 u ∧ (∀ z ∈ Wolff.Q R, 0 ≤ Wolff.lap u z) ∧
        (∀ z ∈ Wolff.Q R, |Wolff.dx u z| ≤ M) ∧ (∀ z ∈ Wolff.Q R, |Wolff.dy u z| ≤ M) ∧
        a ≤ ∫ z in Wolff.Q R ∩
          {z | |Wolff.dx u z| < δ ∧ |Wolff.dy u z| < δ}, Wolff.lap u z :=
  smooth_mass_positive hk hμ hc hp hl hz hm

end Directions
