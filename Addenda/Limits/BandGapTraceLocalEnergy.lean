module

public import Addenda.Limits.BandGapTraceLocalBound

/-!
# The local translated trace carries finite logarithmic energy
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

variable {a : ℂ} {ρ : ℝ}


theorem square_field_global [IsFiniteMeasure μ] (hc : IsCompact E) (hb : ∀ p ∈ E, ‖p‖ ≤ 1)
    (hf : Measurable f) (hl : uniformLight μ E) (ht : uniformTrace μ E f)
    (hh : squareApprox h) (hg : Measurable h) :
    ∃ H : ℝ≥0∞, H ≠ ⊤ ∧ ∀ c : ℂ,
      negativeLogMass ((μ.restrict E).map (fun p => f p + h p)) c ≤ H := by
  rcases E.eq_empty_or_nonempty with he|hn
  · subst E
    exact ⟨0,by simp,fun _ => by simp [negativeLogMass]⟩
  obtain ⟨M,hM,hm⟩ := trace_gradient_bound hc.isClosed hn hl ht
  have hf' : Measurable (fun p => f p + h p) := hf.add hg
  have hu := square_approx_cont hh
  have hv : ContinuousOn h E := hu.mono (fun p hp => unit_in_square (hb p hp))
  have hc' := (trace_continuous_free hc hl ht).add hv
  obtain ⟨D,hd⟩ := hc.exists_bound_of_continuousOn hc'
  obtain ⟨H,hH⟩ := (entropy_Q_compact 4).exists_bound_of_continuousOn hu
  have ha (z : ℂ) (hz : z ∈ Q 4) : ‖h z‖ ≤ |H| := (hH z hz).trans (le_abs_self _)
  refine ⟨ENNReal.ofReal (halfBound 2 (M+1+(|D|+1)+(|H|+1+1))/(2*diskArea)),
    ENNReal.ofReal_ne_top,fun c => ?_⟩
  rcases le_or_gt ‖c‖ (|D|+1) with hq|hq
  · apply damped_neg_fatou hf'
    intro δ hδ
    rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) disk_area_pos),mul_comm]
    exact square_field_bound hc hb hf hl ht hm hh hg ha hq (by positivity) hδ
  rw [trace_log_zero_far μ hf' hc.measurableSet hd
    ((add_le_add (le_abs_self D) le_rfl).trans_lt hq)]
  exact zero_le

theorem square_field_nonpolar [IsFiniteMeasure μ] (hc : IsCompact E) (hp : 0 < μ E)
    (hb : ∀ p ∈ E, ‖p‖ ≤ 1) (hf : Measurable f)
    (hl : uniformLight μ E) (ht : uniformTrace μ E f)
    (hh : squareApprox h) (hg : Measurable h) :
    IsCompact ((fun p => f p + h p) '' E) ∧ ¬ logPolar ((fun p => f p + h p) '' E) := by
  let φ := fun p => f p + h p
  have hφ : Measurable φ := hf.add hg
  have hu : ContinuousOn h E := (square_approx_cont hh).mono (fun p hp => unit_in_square (hb p hp))
  have hi : IsCompact (φ '' E) := hc.image_of_continuousOn ((trace_continuous_free hc hl ht).add hu)
  have hv : ∀ᵐ w ∂(μ.restrict E).map φ, w ∈ φ '' E := by
    rw [ae_map_iff (p := fun w => w ∈ φ '' E) hφ.aemeasurable hi.measurableSet]
    exact (ae_restrict_mem hc.measurableSet).mono fun _ h => Set.mem_image_of_mem _ h
  have hq : 0 < (μ.restrict E).map φ Set.univ := by
    rw [Measure.map_apply hφ MeasurableSet.univ,Set.preimage_univ,Measure.restrict_apply_univ]
    exact hp
  obtain ⟨ν,hν,ha,H,hH,hh⟩ := trace_normalize hq hv (square_field_global hc hb hf hl ht hh hg)
  refine ⟨hi,fun h => ?_⟩
  have he := h _ (Set.Subset.refl _) hi ν hν ha
  have hb := lintegral_mono (μ := ν) (g := fun _ => H) hh
  rw [he,lintegral_const,measure_univ,mul_one] at hb
  exact hH (top_le_iff.mp hb)

end BandGap

end Directions
