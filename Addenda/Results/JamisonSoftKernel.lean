module

public import Directions.Rigidity.Mantle27SoftFormula

/-!
# Smooth logarithmic kernel with variable radius
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Filter MeasureTheory Set BandGap
open scoped Topology Classical
variable {ν : Measure ℂ} [IsFiniteMeasure ν] {K : Set ℂ} {σ : ℂ → ℝ}

theorem jamison_soft_smooth (hk : IsCompact K) (hν : ∀ᵐ y ∂ν, y ∈ K)
    (hc : Continuous σ) (hp : ∀ y, 0 < σ y) :
    ContDiff ℝ 2 (softPotential ν σ) :=
  softPotential_contDiff hk hν hc hp

theorem jamison_soft_grad (hk : IsCompact K) (hν : ∀ᵐ y ∂ν, y ∈ K)
    (hc : Continuous σ) (hp : ∀ y, 0 < σ y) (z : ℂ) :
    (Wolff.dx (softPotential ν σ) z : ℂ) - Complex.I * (Wolff.dy (softPotential ν σ) z : ℂ) =
      ∫ y, softCauchy (σ y) (z-y) ∂ν :=
  softPotential_grad hk hν hc hp z

theorem jamison_soft_lap (hk : IsCompact K) (hν : ∀ᵐ y ∂ν, y ∈ K)
    (hc : Continuous σ) (hp : ∀ y, 0 < σ y) (z : ℂ) :
    Wolff.lap (softPotential ν σ) z = ∫ y, softLap (σ y) (z-y) ∂ν :=
  softPotential_lap hk hν hc hp z

theorem jamison_soft_lap_nonneg (hk : IsCompact K) (hν : ∀ᵐ y ∂ν, y ∈ K)
    (hc : Continuous σ) (hp : ∀ y, 0 < σ y) (z : ℂ) :
    0 ≤ Wolff.lap (softPotential ν σ) z :=
  softPotential_lap_nonneg hk hν hc hp z

end Directions
