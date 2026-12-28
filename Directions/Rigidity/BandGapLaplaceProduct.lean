module

public import Directions.Rigidity.BandGapLaplaceMass

/-!
# Total mass is preserved for arbitrary measurable positive source radii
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


/-- Source-by-source Laplacian prior to the definition of the smoothed potential. -/
def lapCloud (μ : Measure ℂ) (σ : ℂ → ℝ) (z : ℂ) :=
  ∫ y, softLap (σ y) (z-y) ∂μ

theorem lap_cloud_nonneg (μ : Measure ℂ) (σ : ℂ → ℝ) (z : ℂ) :
    0 ≤ lapCloud μ σ z := integral_nonneg (fun _ => soft_lap_nonnegative _ _)

theorem lap_product (μ : Measure ℂ) [IsFiniteMeasure μ] (hs : Measurable σ)
    (hp : ∀ y, 0 < σ y) :
    Integrable (Function.uncurry (fun z y => softLap (σ y) (z-y))) (volume.prod μ) := by
  have hm : Measurable (Function.uncurry (fun z y => softLap (σ y) (z-y))) := by
    unfold Function.uncurry softLap
    fun_prop
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun y => soft_lap_integrable (hp y) y),?_⟩
  refine (integrable_const (2*diskArea)).congr (ae_of_all _ fun y => ?_)
  simp only [Function.uncurry_apply_pair,Real.norm_eq_abs,
    abs_of_nonneg (soft_lap_nonnegative _ _),soft_lap_mass (hp y) y]

theorem lap_cloud_integrable (μ : Measure ℂ) [IsFiniteMeasure μ] (hs : Measurable σ)
    (hp : ∀ y, 0 < σ y) : Integrable (lapCloud μ σ) :=
  (lap_product μ hs hp).integral_prod_left

theorem lap_cloud_total (μ : Measure ℂ) [IsFiniteMeasure μ] (hs : Measurable σ)
    (hp : ∀ y, 0 < σ y) :
    (∫ z, lapCloud μ σ z) = 2 * diskArea * μ.real Set.univ := by
  unfold lapCloud
  rw [integral_integral_swap (lap_product μ hs hp)]
  simp_rw [soft_lap_mass (hp _) _]
  rw [integral_const,smul_eq_mul,mul_comm]

end BandGap

end Directions
