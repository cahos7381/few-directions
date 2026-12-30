module

public import Directions.Rigidity.BandGapMassRegion

/-!
# Fixed Laplacian mass in the low-gradient part of a square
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


variable {K : Set ℂ}

theorem jamison_band_mass_total [IsFiniteMeasure μ] (hk : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (hc : Continuous σ) (hp : ∀ y, 0 < σ y) :
    (∫ z, Wolff.lap (softPotential μ σ) z) = 2 * diskArea * μ.real Set.univ :=
  potential_lap_total hk hμ hc hp

theorem jamison_band_mass_upper [IsFiniteMeasure μ] (hk : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (hc : Continuous σ) (hp : ∀ y, 0 < σ y) (S : Set ℂ) :
    (∫ z in S, Wolff.lap (softPotential μ σ) z) ≤ 2 * diskArea * μ.real Set.univ :=
  potential_lap_upper hk hμ hc hp S

theorem jamison_band_mass_window [IsFiniteMeasure μ] (hk : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (he : 0 < ε) (hE : MeasurableSet E) (hb : ∀ y ∈ E, ‖y‖ ≤ B) (hr : B + ε ≤ R) :
    2 * diskArea * μ.real E ≤ ∫ z in Wolff.Q R ∩ {z | infDist z E ≤ ε},
      Wolff.lap (softPotential μ (s ε E)) z :=
  potential_lap_window hk hμ he hE hb hr

theorem jamison_band_mass_small [IsFiniteMeasure μ] (hk : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (he : 0 < ε) (hE : MeasurableSet E) (hb : ∀ y ∈ E, ‖y‖ ≤ B) (hr : B + ε ≤ R)
    (ht : ∀ z : ℂ, infDist z E ≤ ε →
      ‖∫ y, softCauchy (s ε E y) (z-y) ∂μ‖ < δ) :
    let U := softPotential μ (s ε E)
    2 * diskArea * μ.real E ≤ ∫ z in Wolff.Q R ∩
      {z | |Wolff.dx U z| < δ ∧ |Wolff.dy U z| < δ}, Wolff.lap U z :=
  potential_lap_small hk hμ he hE hb hr ht

end Directions
