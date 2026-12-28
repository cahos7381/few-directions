module

public import Directions.Rigidity.BandGapVariableBound

/-!
# Uniform gradient decay in shrinking neighborhoods of the low-density minimum set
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


theorem soft_small_neighborhood [IsFiniteMeasure μ] (hc : IsClosed E) (hn : E.Nonempty)
    (hl : uniformLight μ E) (hz : ∀ z : ℂ, LogRegular μ z)
    (hm : ∀ p ∈ E, ∀ z : ℂ, planeLog μ p ≤ planeLog μ z) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ ε : ℝ, 0 < ε → ε ≤ D →
      ∀ x : ℂ, infDist x E ≤ D → ‖softGradient μ ε E x‖ < δ := by
  obtain ⟨R,hR,hr⟩ := hl (δ/108) (by positivity)
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have he := (ht.const_mul (104 * μ.real Set.univ / R^2)).const_add (54 * (δ/108))
  rw [mul_zero,add_zero] at he
  have hi : ∀ᶠ D in 𝓝[>] (0:ℝ), D ∈ Set.Ioc 0 (R/4) := Ioc_mem_nhdsGT (by positivity)
  obtain ⟨D,⟨hD,hD'⟩,hD''⟩ :=
    (hi.and
      (he.eventually (gt_mem_nhds (show 54*(δ/108) < δ by linarith)))).exists
  refine ⟨D,hD,fun ε hε hε' x hx => ?_⟩
  have hs : softScale ε E x ≤ D := max_le hε' hx
  have hb := gradient_near hc hn hε (by positivity : 0 ≤ δ/108)
    (by linarith : 4 * softScale ε E x ≤ R) hr hz hm
  exact hb.trans_lt ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ 104 * μ.real Set.univ / R^2))).trans_lt hD'')

theorem soft_uniform_small [IsFiniteMeasure μ] (hc : IsClosed E) (hn : E.Nonempty)
    (hl : uniformLight μ E) (hz : ∀ z : ℂ, LogRegular μ z)
    (hm : ∀ p ∈ E, ∀ z : ℂ, planeLog μ p ≤ planeLog μ z) (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x : ℂ, infDist x E ≤ ε → ‖softGradient μ ε E x‖ < δ := by
  obtain ⟨D,hD,hd⟩ := soft_small_neighborhood hc hn hl hz hm hδ
  filter_upwards [Ioc_mem_nhdsGT hD] with ε hε x hx
  exact hd ε hε.1 hε.2 x (hx.trans hε.2)

end BandGap

end Directions
