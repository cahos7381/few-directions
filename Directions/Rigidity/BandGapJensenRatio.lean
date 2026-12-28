module

public import Directions.Rigidity.BandGapLengthReduction

/-!
# Singular measures have arbitrarily small relative mass on all sufficiently small balls
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν ξ ω η : Measure ℂ} {z w v : ℂ} {D t : ℝ≥0∞}
variable {r s R a u B C : ℝ} {S T : Set ℂ}


/-- The radial, logarithmically weighted mass in Jensen's formula. -/
def diskExcess (μ : Measure ℂ) (z : ℂ) (r : ℝ) :=
  ∫⁻ t in Set.Ioi (0 : ℝ), μ (closedBall z (r * Real.exp (-t)))

theorem singular_ratio [IsFiniteMeasure ω] [IsFiniteMeasure η] (hs : ω ⟂ₘ η) :
    ∀ᵐ z ∂ω, Tendsto (fun r : ℝ => η (closedBall z r) / ω (closedBall z r))
      (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv η ω,
    Measure.rnDeriv_eq_zero_of_mutuallySingular hs.symm Measure.AbsolutelyContinuous.rfl]
    with z hz he
  simpa only [he,Pi.zero_apply] using hz

theorem small_ball_compare [IsFiniteMeasure ω] (hz : z ∈ live ω) (hD : D ≠ ⊤)
    (h : Tendsto (fun r : ℝ => η (closedBall z r) / ω (closedBall z r)) (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, D * η (closedBall z r) ≤ ω (closedBall z r) := by
  have ht := ENNReal.Tendsto.const_mul h (Or.inr hD)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),self_mem_nhdsWithin] with r hr hp
  have h₀ : ω (closedBall z r) ≠ 0 :=
    ((hz r hp).trans_le (measure_mono ball_subset_closedBall)).ne'
  have hb := mul_le_mul_left hr.le (ω (closedBall z r))
  simpa only [mul_assoc, ENNReal.div_mul_cancel h₀ (measure_ne_top _ _),one_mul] using hb

end BandGap

end Directions
