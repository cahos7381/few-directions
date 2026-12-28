module

public import Directions.Rigidity.BandGapCauchyMinimum

/-!
# Vanishing linear density at a potential minimum forces the Cauchy principal value to vanish
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {z w h a b : ℂ} {r s R A B C D δ ε : ℝ}


theorem cauchy_density_bound [IsFiniteMeasure μ] (hr : 0 < r) (hR : 2*r ≤ R)
    (hA : 0 ≤ A) (hl : lightUntil μ z A R)
    (hz : ∀ x : ℂ, LogRegular μ x) (hmin : ∀ x : ℂ, planeLog μ z ≤ planeLog μ x) :
    ‖truncatedCauchy μ z r‖ ≤ 6*A + (4 * μ.real Set.univ / R^2) * r := by
  have h₀ : 0 < 2*r := by positivity
  rw [← mul_le_mul_iff_right₀ hr]
  refine (cauchy_at_minimum hr hz hmin).trans ?_
  refine (add_le_add (light_near hl hA h₀ hR)
    (light_tail hl hA (h₀.trans_le hR) hr)).trans_eq ?_
  ring

theorem cauchy_tends_zero [IsFiniteMeasure μ] (h : ZeroLineDensity μ z)
    (hz : ∀ x : ℂ, LogRegular μ x) (hmin : ∀ x : ℂ, planeLog μ z ≤ planeLog μ x) :
    Tendsto (truncatedCauchy μ z) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨R,hR,hl⟩ := light_eventually h (show 0 < ε/12 by positivity)
  have h₀ : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht : Tendsto (fun r : ℝ => 6*(ε/12) + (4 * μ.real Set.univ / R^2) * r)
      (𝓝[>] 0) (𝓝 (6*(ε/12))) := by
    simpa only [id_eq,mul_zero,add_zero] using
      (h₀.const_mul
        (4 * μ.real Set.univ / R^2)).const_add (6*(ε/12))
  filter_upwards [Ioc_mem_nhdsGT (show 0 < R/2 by positivity),
    ht.eventually (gt_mem_nhds (show 6*(ε/12) < ε by linarith))] with r hr hu
  rw [dist_zero_right]
  exact (cauchy_density_bound hr.1 (by linarith [hr.2]) (by positivity) hl hz hmin).trans_lt hu

end BandGap

end Directions
