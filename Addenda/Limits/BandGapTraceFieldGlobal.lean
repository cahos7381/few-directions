module

public import Addenda.Limits.BandGapTraceFieldBound

/-!
# Every translate of the external-field trace has finite logarithmic integral on compact pieces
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

variable {u v : ℂ → ℝ} {D L : ℝ} {h : ℂ → ℂ}


theorem field_log_global [IsFiniteMeasure μ] (hc : IsCompact E) (hf : Measurable f)
    (hl : uniformLight μ E) (ht : uniformTrace μ E f) (hh : positiveTraceField h) :
    ∃ H : ℝ≥0∞, H ≠ ⊤ ∧ ∀ c : ℂ,
      negativeLogMass ((μ.restrict E).map (fun p => f p + h p)) c ≤ H := by
  rcases E.eq_empty_or_nonempty with he|hn
  · subst E
    exact ⟨0,by simp,fun _ => by simp [negativeLogMass]⟩
  obtain ⟨M,hM,hm⟩ := trace_gradient_bound hc.isClosed hn hl ht
  obtain ⟨B,hb⟩ := hc.isBounded.exists_norm_le
  let R := |B|+1
  have hR : 0 < R := by unfold R; positivity
  have hr : B < R := by unfold R; linarith only [le_abs_self B]
  have hf' : Measurable (fun p => f p + h p) := hf.add hh.1.measurable
  have hc' := (trace_continuous_free hc hl ht).add hh.1.continuousOn
  obtain ⟨D,hd⟩ := hc.exists_bound_of_continuousOn hc'
  obtain ⟨H,hH⟩ := (entropy_Q_compact (R+2)).exists_bound_of_continuousOn hh.1.continuousOn
  have ha (z : ℂ) (hz : z ∈ Q (R+2)) : ‖h z‖ ≤ |H| := (hH z hz).trans (le_abs_self _)
  refine ⟨ENNReal.ofReal (halfBound R (M+1+(|D|+1)+(|H|+1))/(2*diskArea)),
    ENNReal.ofReal_ne_top,fun c => ?_⟩
  rcases le_or_gt ‖c‖ (|D|+1) with hq|hq
  · apply damped_neg_fatou hf'
    intro δ hδ
    rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) disk_area_pos),mul_comm]
    exact field_log_bound hc hb hR hr hf hl ht hm hh ha hq (by positivity) hδ
  rw [trace_log_zero_far μ hf' hc.measurableSet hd
    ((add_le_add (le_abs_self D) le_rfl).trans_lt hq)]
  exact zero_le

theorem field_law_regular [IsFiniteMeasure μ] (hc : IsCompact E) (hf : Measurable f)
    (hl : uniformLight μ E) (ht : uniformTrace μ E f) (hh : positiveTraceField h) (c : ℂ) :
    LogRegular ((μ.restrict E).map (fun p => f p + h p)) c := by
  have hv : ContinuousOn (fun p => f p + h p) E :=
    (trace_continuous_free hc hl ht).add hh.1.continuousOn
  have hf' : Measurable (fun p => f p + h p) := hf.add hh.1.measurable
  have hi := hc.image_of_continuousOn hv
  have hu : ∀ᵐ w ∂(μ.restrict E).map (fun p => f p + h p), w ∈ (fun p => f p + h p) '' E := by
    rw [ae_map_iff (p := fun w => w ∈ (fun p => f p + h p) '' E)
      hf'.aemeasurable hi.measurableSet]
    exact (ae_restrict_mem hc.measurableSet).mono fun _ h => Set.mem_image_of_mem _ h
  obtain ⟨H,hH,hw⟩ := field_log_global hc hf hl ht hh
  exact (negative_finite_iff hi hu).mp (ne_top_of_le_ne_top hH (hw c))

end BandGap

end Directions
