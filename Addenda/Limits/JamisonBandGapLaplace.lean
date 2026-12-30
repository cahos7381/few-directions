module

public import Directions.Rigidity.BandGapLaplaceWindow

/-!
# Conserved total mass and local retention of the quartic Laplacian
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


variable {S T : Set ℂ} {t u : ℝ}


variable {σ : ℂ → ℝ}

theorem jamison_band_laplace_mass (hr : 0 < r) (y : ℂ) :
    (∫ z, softLap r (z-y)) = 2 * diskArea :=
  soft_lap_mass hr y

theorem jamison_band_laplace_total (μ : Measure ℂ) [IsFiniteMeasure μ] (hs : Measurable σ)
    (hp : ∀ y, 0 < σ y) :
    (∫ z, lapCloud μ σ z) = 2 * diskArea * μ.real Set.univ :=
  lap_cloud_total μ hs hp

theorem jamison_band_laplace_lower (μ : Measure ℂ) [IsFiniteMeasure μ]
    (he : 0 < ε) (hE : MeasurableSet E) (hs : ∀ y ∈ E, Metric.ball y ε ⊆ S) :
    2 * diskArea * μ.real E ≤ ∫ z in S, ∫ y, softLap (s ε E y) (z-y) ∂μ :=
  soft_lap_lower μ he hE hs

theorem jamison_band_laplace_window (μ : Measure ℂ) [IsFiniteMeasure μ]
    (he : 0 < ε) (hE : MeasurableSet E) (hb : ∀ y ∈ E, ‖y‖ ≤ B) (hr : B + ε ≤ R) :
    2 * diskArea * μ.real E ≤
      ∫ z in Wolff.Q R ∩ {z | infDist z E ≤ ε}, lapCloud μ (s ε E) z :=
  soft_lap_window μ he hE hb hr

end Directions
