module

public import Directions.Rigidity.BandGapLaplaceLocal

/-!
# A fixed amount of Laplacian mass remains in the low-gradient part of the square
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


theorem lap_window_inclusion (hb : ∀ y ∈ E, ‖y‖ ≤ B) (hr : B + ε ≤ R) (hy : y ∈ E) :
    Metric.ball y ε ⊆ Wolff.Q R ∩ {z | infDist z E ≤ ε} := by
  intro z hz
  have ht := Metric.mem_ball.mp hz
  have hn : ‖z‖ ≤ R := by
    have hu := dist_triangle z y 0
    rw [dist_zero_right,dist_zero_right] at hu
    linarith [hb y hy]
  exact ⟨⟨(abs_re_le_norm z).trans hn,(abs_im_le_norm z).trans hn⟩,
    (infDist_le_dist_of_mem hy).trans ht.le⟩

theorem soft_lap_window (μ : Measure ℂ) [IsFiniteMeasure μ]
    (he : 0 < ε) (hE : MeasurableSet E) (hb : ∀ y ∈ E, ‖y‖ ≤ B) (hr : B + ε ≤ R) :
    2 * diskArea * μ.real E ≤
      ∫ z in Wolff.Q R ∩ {z | infDist z E ≤ ε}, lapCloud μ (s ε E) z := by
  exact soft_lap_lower μ he hE (fun _ hy => lap_window_inclusion hb hr hy)

theorem soft_lap_area (μ : Measure ℂ) [IsFiniteMeasure μ] (he : 0 < ε) (E : Set ℂ) :
    (∫ z, lapCloud μ (s ε E) z) = 2 * diskArea * μ.real Set.univ := by
  have hm : Measurable (s ε E) :=
    (continuous_const.max ((continuous_infDist_pt E).div_const 2)).measurable
  exact lap_cloud_total μ hm (fun _ => he.trans_le (le_max_left _ _))

end BandGap

end Directions
