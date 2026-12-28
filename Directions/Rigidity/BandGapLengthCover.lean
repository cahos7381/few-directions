module

public import Directions.Rigidity.BandGapAbsoluteReduction

/-!
# Countably many uniform length bounds cover the points of zero density
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ξ : Measure ℂ} {S T : Set ℂ} {p : ℂ} {C u r : ℝ}


/-- Uniform control on closed balls through radius u. -/
def smallLinear (μ : Measure ℂ) (C u : ℝ) :=
  {p : ℂ | ∀ r : ℝ, 0 ≤ r → r ≤ u → C * μ.real (closedBall p r) ≤ r}

theorem small_linear_cover [NullSingletonClass μ] (h : ZeroLineDensity μ p)
    (hC : 0 < C) : ∃ q : PosRat, p ∈ smallLinear μ C (ratVal q) := by
  obtain ⟨u,hu,he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (h.eventually (gt_mem_nhds (by positivity : 0 < 1/C)))
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show 0 < u from hu)
  refine ⟨⟨q,hq⟩,?_⟩
  intro r hr hr'
  rcases hr.eq_or_lt with h₀|h₀
  · subst r
    simp only [closedBall_zero,measureReal_def,measure_singleton,ENNReal.toReal_zero,
      mul_zero,le_refl]
  have h₁ : μ.real (closedBall p r) / r < 1/C := he ⟨h₀,hr'.trans hq'.le⟩
  rw [div_lt_div_iff₀ h₀ hC,one_mul,mul_comm] at h₁
  exact h₁.le

theorem small_linear_directed (μ : Measure ℂ) (S : Set ℂ) (C : ℝ) :
    _root_.Directed (· ⊆ ·) (fun q : PosRat => S ∩ smallLinear μ C (ratVal q)) := by
  intro a b
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min (show 0 < ratVal a from a.property)
    (show 0 < ratVal b from b.property))
  exact ⟨⟨q,hq⟩,
    fun _ h => ⟨h.1,fun r hr hr' => h.2 r hr (hr'.trans (lt_min_iff.mp hq').1.le)⟩,
    fun _ h => ⟨h.1,fun r hr hr' => h.2 r hr (hr'.trans (lt_min_iff.mp hq').2.le)⟩⟩

end BandGap

end Directions
