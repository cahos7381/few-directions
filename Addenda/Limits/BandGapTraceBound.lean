module

public import Addenda.Limits.BandGapTraceGradient

/-!
# The gradient is uniformly bounded everywhere and converges on every source disk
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


theorem trace_gradient_ball [IsFiniteMeasure μ] (hl : uniformLight μ E)
    (ht : uniformTrace μ E f) (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p ∈ E, ∀ z ∈ closedBall p ε,
      ‖softGradient μ ε E z - f p‖ < δ := by
  obtain ⟨D,hD,h⟩ := trace_gradient_small hl ht hδ
  filter_upwards [Ioc_mem_nhdsGT hD] with ε he p hp z hz
  rw [mem_closedBall,dist_eq_norm] at hz
  refine h ε he.1 z p hp (hz.trans (le_max_left _ _)) ?_
  exact max_le he.2 ((infDist_le_dist_of_mem hp).trans (by rw [dist_eq_norm];exact hz.trans he.2))

theorem trace_gradient_bound [IsFiniteMeasure μ] (hc : IsClosed E) (hn : E.Nonempty)
    (hl : uniformLight μ E) (ht : uniformTrace μ E f) :
    ∃ M : ℝ, 0 < M ∧ ∀ ε : ℝ, 0 < ε → ∀ z : ℂ, ‖softGradient μ ε E z‖ ≤ M := by
  obtain ⟨B,hB,hb⟩ := trace_bounded ht
  obtain ⟨D,hD,h⟩ := trace_gradient_small hl ht one_pos
  refine ⟨max (1+B) ((6/D) * μ.real Set.univ),by positivity,fun ε he z => ?_⟩
  by_cases hs : softScale ε E z ≤ D
  · obtain ⟨p,hp,hd⟩ := hc.exists_infDist_eq_dist hn z
    rw [dist_eq_norm] at hd
    have hh := h ε he z p hp (hd.ge.trans (le_max_right _ _)) hs
    exact (norm_le_norm_sub_add _ (f p)).trans
      ((add_le_add hh.le (hb p hp)).trans (le_max_left _ _))
  apply (gradient_total μ he E z).trans
  exact (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by norm_num) hD (not_le.mp hs).le)
      measureReal_nonneg).trans (le_max_right _ _)

end BandGap

end Directions
