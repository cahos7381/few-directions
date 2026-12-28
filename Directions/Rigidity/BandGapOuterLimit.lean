module

public import Directions.Rigidity.BandGapOuterIntegrated

/-!
# The angular mass bound after collapsing the outer neighborhood
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {γ β ν : Measure ℝ} {v w r s t u c d D ε K : ℝ}
variable {G : Set ℝ} {R H : ℝ → ℝ}


theorem outer_shell_vanishes (γ : Measure ℝ) [IsFiniteMeasure γ] (G : Set ℝ) :
    Tendsto (fun D => γ.real (outerShell G D)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hm : Monotone (outerShell G) := by
    intro s t hst w hw
    exact ⟨hw.1,hw.2.trans (by linarith)⟩
  have h := tendsto_measure_biInter_gt (μ:=γ) (a:=(0:ℝ))
    (fun t _ => (outer_shell_measurable G t).nullMeasurableSet)
    (fun _ _ _ hst => hm hst) ⟨1,by norm_num,measure_ne_top _ _⟩
  have hz : (⋂ t > (0:ℝ), outerShell G t) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    intro w hw
    rw [Set.mem_iInter₂] at hw
    have hp := (hw 1 (by norm_num)).1
    have he := (hw (gapDist G w/4) (by positivity)).2
    linarith
  rw [hz,measure_empty] at h
  have hw := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at hw
  exact hw

theorem null_gap_bound [IsFiniteMeasure γ] [IsFiniteMeasure β]
    (hg : IsClosed G) (hn : G.Nonempty) (hz : volume G = 0)
    (hb : ∀ᵐ w ∂β, w ∈ G) (hc : c ≤ 1) (hc' : 0 < c)
    (hk : 0 ≤ K) (he : 0 ≤ ε)
    (hx : ∀ᶠ D in 𝓝[>] (0:ℝ), GapEstimate β γ G c K ε D) :
    c * β.real Set.univ ≤ ε * γ.real Set.univ := by
  have ht := ((outer_shell_vanishes γ G).const_mul (2*K)).add_const (ε * γ.real Set.univ)
  rw [mul_zero,zero_add] at ht
  refine le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_
  filter_upwards [hx,self_mem_nhdsWithin] with D hD hd
  exact gap_real_bound hg hn hz hb hc hc' hd hk he hD

end BandGap

end Directions
