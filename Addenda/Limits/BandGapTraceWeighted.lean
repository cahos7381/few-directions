module

public import Addenda.Limits.BandGapTracePotential

/-!
# Transfer of lower bounds from each source disk to a weighted Laplacian integral
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric Wolff
open scoped Topology ENNReal

variable {μ : Measure ℂ} {p z w x y c : ℂ} {r t d R M A δ ε : ℝ}
    {K E S T : Set ℂ} {f : ℂ → ℂ}

variable {b g : ℂ → ℝ} {B : ℝ}


theorem weighted_single (hr : 0 < r) (hs : Metric.ball y r ⊆ S)
    (hg : Measurable g) (hb : ∀ z, ‖g z‖ ≤ M) (h : ∀ z ∈ Metric.ball y r, B ≤ g z) :
    2 * diskArea * B ≤ ∫ z in S, g z * softLap r (z-y) := by
  rw [← soft_lap_mass_on hr hs,mul_comm,← integral_const_mul]
  have hi := (soft_lap_integrable hr y).integrableOn (s := S)
  apply integral_mono (hi.const_mul _) (hi.bdd_mul hg.aestronglyMeasurable (ae_of_all _ hb))
  intro z
  by_cases hz : z ∈ Metric.ball y r
  · exact mul_le_mul_of_nonneg_right (h z hz) (soft_lap_nonnegative _ _)
  have he : softLap r (z-y) = 0 := by
    change 4 / r^2 * lapHat r y z = 0
    rw [hat_zero hr hz,mul_zero]
  simp only [he,mul_zero,le_refl]

theorem weighted_transfer [IsFiniteMeasure μ] (he : 0 < ε) (hE : MeasurableSet E)
    (hS : ∀ y ∈ E, Metric.ball y ε ⊆ S) (hi : IntegrableOn b E μ)
    (hg : Measurable g) (hn : ∀ z, 0 ≤ g z) (hb : ∀ z, ‖g z‖ ≤ M)
    (h : ∀ y ∈ E, ∀ z ∈ Metric.ball y ε, b y ≤ g z) :
    2 * diskArea * (∫ y in E, b y ∂μ) ≤ ∫ z in S, g z * lapCloud μ (s ε E) z := by
  have hp := (lap_product μ (variable_continuous ε E).measurable (soft_radius_pos he E)).mono_measure
    (Measure.prod_mono (Measure.restrict_le_self (s := S)) le_rfl)
  have hw : Integrable
      (Function.uncurry (fun z y => g z * softLap (s ε E y) (z-y))) ((volume.restrict S).prod μ) :=
    hp.bdd_mul (hg.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun v => hb v.1)
  have heq (z : ℂ) : g z * lapCloud μ (s ε E) z =
      ∫ y, g z * softLap (s ε E y) (z-y) ∂μ := (integral_const_mul _ _).symm
  simp_rw [heq]
  rw [integral_integral_swap hw,← integral_const_mul,← integral_indicator hE]
  apply integral_mono (IntegrableOn.integrable_indicator (hi.const_mul _) hE) hw.integral_prod_right
  intro y
  by_cases hy : y ∈ E
  · rw [Set.indicator_of_mem hy]
    have hv : s ε E y = ε := by
      rw [s,infDist_zero_of_mem hy,zero_div,max_eq_left he.le]
    simp only [Function.uncurry,hv]
    exact weighted_single he (hS y hy) hg hb (h y hy)
  rw [Set.indicator_of_notMem hy]
  exact integral_nonneg fun z => mul_nonneg (hn z) (soft_lap_nonnegative _ _)

end BandGap

end Directions
