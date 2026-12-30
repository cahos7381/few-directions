module

public import Addenda.Limits.BandGapTraceLogFatou

/-!
# One finite bound holds for all target values in the entire complex plane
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


theorem trace_log_zero_far (μ : Measure ℂ) (hf : Measurable f)
    (hE : MeasurableSet E) (hb : ∀ p ∈ E, ‖f p‖ ≤ B) (hc : B+1 < ‖c‖) :
    negativeLogMass ((μ.restrict E).map f) c = 0 := by
  rw [negativeLogMass,lintegral_map (negative_log_measurable c) hf]
  apply (lintegral_eq_zero_iff' ((negative_log_measurable c).comp hf).aemeasurable).mpr
  filter_upwards [ae_restrict_mem hE] with p hp
  have hd : 1 ≤ ‖c - f p‖ :=
    (show 1 ≤ ‖c‖ - ‖f p‖ by linarith only [hb p hp,hc]).trans (norm_sub_norm_le _ _)
  have hn : f p ≠ c := by
    intro he
    rw [he,sub_self,norm_zero] at hd
    exact one_pos.not_ge hd
  change negativeLogKernel c (f p) = 0
  rw [negativeLogKernel,ite_eq_right hn,ENNReal.ofReal_eq_zero]
  exact neg_nonpos.mpr (Real.log_nonneg hd)

theorem trace_log_global [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hc : IsCompact E) (hf : Measurable f)
    (hl : uniformLight μ E) (ht : uniformTrace μ E f) :
    ∃ H : ℝ≥0∞, H ≠ ⊤ ∧ ∀ c : ℂ, negativeLogMass ((μ.restrict E).map f) c ≤ H := by
  rcases E.eq_empty_or_nonempty with he|hn
  · subst E
    exact ⟨0,by simp,fun _ => by simp [negativeLogMass]⟩
  obtain ⟨M,hM,hm⟩ := trace_gradient_bound hc.isClosed hn hl ht
  obtain ⟨B,hb⟩ := hc.isBounded.exists_norm_le
  obtain ⟨D,hD,hd⟩ := trace_bounded ht
  have hR : 0 < |B|+1 := by positivity
  have hr : B < |B|+1 := by linarith only [le_abs_self B]
  refine ⟨ENNReal.ofReal (halfBound (|B|+1) (M+(D+1))/(2*diskArea)),
    ENNReal.ofReal_ne_top,fun c => ?_⟩
  rcases le_or_gt ‖c‖ (D+1) with hh|hh
  · exact trace_log_local hk hμ hc hb hR hr hf hl ht hm (by positivity) hh
  rw [trace_log_zero_far μ hf hc.measurableSet hd hh]
  exact zero_le

end BandGap

end Directions
