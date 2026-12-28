module

public import Directions.Reduction.BandGapKernelBall

/-!
# Power-law anti-concentration under the limiting direction ratio three halves
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

variable {μ : Measure ℂ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
variable {P : ℕ → Finset ℂ} {S : Set ℂ} {B : ℝ}

/-- Endpoint anti-concentration. No fixed deficit in the direction ratio is needed. -/
theorem endpoint_power (hg : ∀ i, General (P i)) (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (hs : ∀ p ∈ S, ∀ r : ℝ, 0 < r → 0 < μ (Metric.ball p r))
    (ht : ∀ᵐ p ∂μ, p ∈ S ∧ TwoLimits S p)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ᶠ i in atTop, ∀ z : ℂ, ∀ r : ℝ, 0 ≤ r →
      (((P i).filter (fun p => ‖p-z‖ ≤ r)).card:ℝ) ≤
        max 1 (C * (P i).card * r^α) := by
  obtain ⟨a, ha, hslack⟩ := uniform_slack hl hp hn hdiam hs ht
  have he := (inverse_bounds ha).1
  obtain ⟨R, hR, hR', hcoarse⟩ := coarse_scale hl hp hn hdiam he
  obtain ⟨q, hq, hq', hstep, hB⟩ := choose_step B ha hR
  have hexp := exponent_pos ha hq (tiny_step ha hq hstep).1
  refine ⟨2 * (8 / (q^a * R)) ^ ((exponent a q)⁻¹), (exponent a q)⁻¹,
    by positivity, by positivity, ?_⟩
  filter_upwards [hslack, hcoarse, hm _ he] with i hi hc hm'
  exact fun z r hr =>
    endpoint_ball (hg i) (hdiam i) ha hR hq hstep hB hc hR' hq' hm' hi z hr

end BandGap

end Directions
