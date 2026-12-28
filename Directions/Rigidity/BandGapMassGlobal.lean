module

public import Directions.Rigidity.BandGapLaplaceWindow
public import Directions.Rigidity.Mantle27SoftFormula

/-!
# Total and regional upper bounds for the actual potential Laplacian
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {z w h a b x y p : ℂ} {r R A B C D δ ε d : ℝ}
variable {E : Set ℂ}


variable {S T : Set ℂ} {t u : ℝ}


variable {σ : ℂ → ℝ}


variable {K : Set ℂ}


theorem soft_lap_function [IsFiniteMeasure μ] (hk : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (hc : Continuous σ) (hp : ∀ y, 0 < σ y) :
    Wolff.lap (softPotential μ σ) = lapCloud μ σ := by
  exact funext (softPotential_lap hk hμ hc hp)

theorem potential_lap_integrable [IsFiniteMeasure μ] (hk : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (hc : Continuous σ) (hp : ∀ y, 0 < σ y) :
    Integrable (Wolff.lap (softPotential μ σ)) := by
  rw [soft_lap_function hk hμ hc hp]
  exact lap_cloud_integrable μ hc.measurable hp

theorem potential_lap_total [IsFiniteMeasure μ] (hk : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (hc : Continuous σ) (hp : ∀ y, 0 < σ y) :
    (∫ z, Wolff.lap (softPotential μ σ) z) = 2 * diskArea * μ.real Set.univ := by
  rw [soft_lap_function hk hμ hc hp]
  exact lap_cloud_total μ hc.measurable hp

theorem potential_lap_upper [IsFiniteMeasure μ] (hk : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (hc : Continuous σ) (hp : ∀ y, 0 < σ y) (S : Set ℂ) :
    (∫ z in S, Wolff.lap (softPotential μ σ) z) ≤ 2 * diskArea * μ.real Set.univ := by
  rw [← potential_lap_total hk hμ hc hp]
  exact integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ (softPotential_lap_nonneg hk hμ hc hp)) (potential_lap_integrable hk hμ hc hp)

end BandGap

end Directions
