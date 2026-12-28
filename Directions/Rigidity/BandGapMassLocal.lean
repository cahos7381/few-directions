module

public import Directions.Rigidity.BandGapMassGlobal

/-!
# A fixed positive mass remains in the part of the square near E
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


theorem potential_lap_lower [IsFiniteMeasure μ] (hk : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (he : 0 < ε) (hE : MeasurableSet E) (hs : ∀ y ∈ E, Metric.ball y ε ⊆ S) :
    2 * diskArea * μ.real E ≤ ∫ z in S, Wolff.lap (softPotential μ (s ε E)) z := by
  have hc : Continuous (s ε E) := continuous_const.max ((continuous_infDist_pt E).div_const 2)
  rw [soft_lap_function hk hμ hc (fun _ => he.trans_le (le_max_left _ _))]
  exact soft_lap_lower μ he hE hs

theorem potential_lap_window [IsFiniteMeasure μ] (hk : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (he : 0 < ε) (hE : MeasurableSet E) (hb : ∀ y ∈ E, ‖y‖ ≤ B) (hr : B + ε ≤ R) :
    2 * diskArea * μ.real E ≤ ∫ z in Wolff.Q R ∩ {z | infDist z E ≤ ε},
      Wolff.lap (softPotential μ (s ε E)) z := by
  exact potential_lap_lower hk hμ he hE (fun _ hy => lap_window_inclusion hb hr hy)

end BandGap

end Directions
