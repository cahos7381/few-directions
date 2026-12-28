module

public import Directions.Rigidity.BandGapLaplaceProduct

/-!
# A localization inequality: all sources whose disks fit into a set contribute their full mass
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


theorem soft_lap_mass_on (hr : 0 < r) (hs : Metric.ball y r ⊆ S) :
    (∫ z in S, softLap r (z-y)) = 2 * diskArea := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,soft_lap_mass hr y]
  intro z hz
  change 4 / r^2 * lapHat r y z = 0
  rw [hat_zero hr (fun h => hz (hs h)),mul_zero]

theorem lap_cloud_lower (μ : Measure ℂ) [IsFiniteMeasure μ] (hs : Measurable σ)
    (hp : ∀ y, 0 < σ y) (hE : MeasurableSet E) (hb : ∀ y ∈ E, Metric.ball y (σ y) ⊆ S) :
    2 * diskArea * μ.real E ≤ ∫ z in S, lapCloud μ σ z := by
  have hi := (lap_product μ hs hp).mono_measure
    (Measure.prod_mono (Measure.restrict_le_self (s:=S)) le_rfl)
  unfold lapCloud
  rw [integral_integral_swap hi,mul_comm,← smul_eq_mul,← integral_indicator_const _ hE]
  refine integral_mono ((integrable_const _).indicator hE) hi.integral_prod_right ?_
  intro y
  by_cases hy : y ∈ E
  · rw [Set.indicator_of_mem hy]
    exact (soft_lap_mass_on (hp y) (hb y hy)).ge
  rw [Set.indicator_of_notMem hy]
  exact integral_nonneg (fun _ => soft_lap_nonnegative _ _)

theorem soft_lap_lower (μ : Measure ℂ) [IsFiniteMeasure μ]
    (he : 0 < ε) (hE : MeasurableSet E) (hs : ∀ y ∈ E, Metric.ball y ε ⊆ S) :
    2 * diskArea * μ.real E ≤ ∫ z in S, ∫ y, softLap (s ε E y) (z-y) ∂μ := by
  have hm : Measurable (s ε E) :=
    (continuous_const.max ((continuous_infDist_pt E).div_const 2)).measurable
  exact lap_cloud_lower μ hm (fun _ => he.trans_le (le_max_left _ _)) hE
    (fun y hy => by simpa only [s,infDist_zero_of_mem hy,zero_div,max_eq_left he.le] using hs y hy)

end BandGap

end Directions
