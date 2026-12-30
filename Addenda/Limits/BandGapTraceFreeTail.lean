module

public import Addenda.Limits.BandGapTraceFreeSites

/-!
# Approximating smoothed gradients uniformly by restrictions to compact sets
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

variable {C H : ℝ}


theorem soft_tail_estimate (μ : Measure ℂ) [IsFiniteMeasure μ] (he : 0 < ε)
    (hK : MeasurableSet K) (E : Set ℂ) (z : ℂ) :
    ‖softGradient μ ε E z - softGradient (μ.restrict K) ε E z‖ ≤
      2 / ε * μ.real Kᶜ := by
  unfold softGradient
  rw [← integral_add_compl hK (soft_kernel_integrable μ he E z),add_sub_cancel_left]
  apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
  intro y _
  refine (soft_cauchy_size (soft_radius_pos he E y) _).trans ?_
  exact div_le_div_of_nonneg_left (by norm_num) he
    ((show ε ≤ s ε E y from le_max_left ..).trans (le_max_right ..))

theorem soft_compact_approx (μ : Measure ℂ) [IsFiniteMeasure μ] (hc : IsCompact E)
    (he : 0 < ε) (hδ : 0 < δ) :
    ∃ K : Set ℂ, IsCompact K ∧ E ⊆ K ∧ ∀ z,
      ‖softGradient μ ε E z - softGradient (μ.restrict K) ε E z‖ < δ := by
  obtain ⟨L,_,hL,hm⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt
    (measure_ne_top μ _) (ENNReal.ofReal_pos.mpr (show 0 < δ/(2/ε) by positivity)).ne'
  refine ⟨E ∪ L,hc.union hL,Set.subset_union_left,fun z => ?_⟩
  have hq : μ (E ∪ L)ᶜ < ENNReal.ofReal (δ/(2/ε)) := by
    refine lt_of_le_of_lt (measure_mono ?_) hm
    intro p hp
    exact ⟨Set.mem_univ p,fun h => hp (Or.inr h)⟩
  exact (soft_tail_estimate μ he (hc.union hL).measurableSet E z).trans_lt
    ((lt_div_iff₀' (by positivity : 0 < 2/ε)).mp (ENNReal.toReal_lt_of_lt_ofReal hq))

end BandGap

end Directions
