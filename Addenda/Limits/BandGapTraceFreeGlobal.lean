module

public import Addenda.Limits.BandGapTraceFreeWeight

/-!
# Unrestricted source measures and uniform logarithmic bounds on every compact piece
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

theorem trace_log_local_free [IsFiniteMeasure μ] (hc : IsCompact E) (hb : ∀ p ∈ E, ‖p‖ ≤ B)
    (hR : 0 < R) (hr : B < R) (hf : Measurable f)
    (hl : uniformLight μ E) (ht : uniformTrace μ E f)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ z, ‖softGradient μ ε E z‖ ≤ M)
    (hM : 0 < M+1+C) (hd : ‖c‖ ≤ C) :
    negativeLogMass ((μ.restrict E).map f) c ≤
      ENNReal.ofReal (halfBound R (M+1+C) / (2 * diskArea)) := by
  apply damped_neg_fatou hf
  intro δ hδ
  rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) disk_area_pos),mul_comm]
  exact trace_log_bound_free hc hb hR hr hf hl ht hm hM hd hδ

theorem trace_log_global_free [IsFiniteMeasure μ] (hc : IsCompact E) (hf : Measurable f)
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
  refine ⟨ENNReal.ofReal (halfBound (|B|+1) (M+1+(D+1))/(2*diskArea)),
    ENNReal.ofReal_ne_top,fun c => ?_⟩
  rcases le_or_gt ‖c‖ (D+1) with hh|hh
  · exact trace_log_local_free hc hb hR hr hf hl ht hm (by positivity) hh
  rw [trace_log_zero_far μ hf hc.measurableSet hd hh]
  exact zero_le

theorem trace_law_regular_free [IsFiniteMeasure μ] (hc : IsCompact E) (hf : Measurable f)
    (hl : uniformLight μ E) (ht : uniformTrace μ E f) (c : ℂ) :
    LogRegular ((μ.restrict E).map f) c := by
  obtain ⟨S,hS,hs⟩ := trace_law_compact hc.measurableSet hf ht
  obtain ⟨H,hH,hh⟩ := trace_log_global_free hc hf hl ht
  exact (negative_finite_iff hS hs).mp (ne_top_of_le_ne_top hH (hh c))

theorem trace_law_energy_free [IsFiniteMeasure μ] (hc : IsCompact E) (hf : Measurable f)
    (hl : uniformLight μ E) (ht : uniformTrace μ E f) :
    let ν := (μ.restrict E).map f
    (∫⁻ c, negativeLogMass ν c ∂ν) ≠ ⊤ := by
  intro ν
  obtain ⟨H,hH,hh⟩ := trace_log_global_free hc hf hl ht
  refine ne_top_of_le_ne_top ?_ (lintegral_mono (g := fun _ => H) hh)
  rw [lintegral_const]
  exact ENNReal.mul_ne_top hH (measure_ne_top _ _)

end BandGap

end Directions
