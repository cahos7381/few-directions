module

public import Addenda.Limits.BandGapTraceLocalTaylor

/-!
# Uniform approximation preserves the logarithmic estimate on the unit disk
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


theorem unit_in_square (hp : ‖p‖ ≤ 1) : p ∈ Q 4 := by
  have hm := hp.trans (by norm_num : (1:ℝ) ≤ 4)
  exact ⟨(abs_re_le_norm p).trans hm,(abs_im_le_norm p).trans hm⟩

theorem square_field_bound [IsFiniteMeasure μ] (hc : IsCompact E)
    (hb : ∀ p ∈ E, ‖p‖ ≤ 1) (hf : Measurable f)
    (hl : uniformLight μ E) (ht : uniformTrace μ E f)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ z, ‖softGradient μ ε E z‖ ≤ M)
    (hh : squareApprox h) (hg : Measurable h) (hH : ∀ z ∈ Q 4, ‖h z‖ ≤ H)
    (hd : ‖c‖ ≤ C) (hD : 0 < M+1+C+(H+1+1)) (hδ : 0 < δ) :
    2 * diskArea * (∫ p in E, dampedNeg (fun p => f p + h p) c δ p ∂μ) ≤
      halfBound 2 (M+1+C+(H+1+1)) := by
  obtain ⟨u,hu,ha⟩ := hh _ (lt_min (half_pos hδ) one_pos)
  have hv (z : ℂ) (hz : z ∈ Q (2+2)) : ‖u z‖ ≤ H+1 := by
    rw [show (2:ℝ)+2=4 by norm_num] at hz
    exact (norm_le_norm_sub_add _ (h z)).trans
      ((add_le_add (lt_min_iff.mp (ha z hz)).2.le (hH z hz)).trans_eq (add_comm _ _))
  have hq := field_log_bound hc hb (by norm_num : (0:ℝ)<2)
    (by norm_num) hf hl ht hm (holomorphic_positive_field hu) hv hd hD (half_pos hδ)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) disk_area_pos.le)) hq
  have hf' : Measurable (fun p => f p + h p) := hf.add hg
  have hu' : Measurable (fun p => f p + u p) := hf.add hu.continuous.measurable
  apply setIntegral_mono_on (damped_neg_integrable μ hf' c hδ).integrableOn
    (damped_neg_integrable μ hu' c (half_pos hδ)).integrableOn hc.measurableSet
  intro p hp
  apply neglog_mono (add_pos_of_pos_of_nonneg (half_pos hδ) (norm_nonneg _))
  have h₁ := (lt_min_iff.mp (ha p (unit_in_square (hb p hp)))).1
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (f p + u p) (f p + h p) c
  rw [add_sub_add_left_eq_sub] at h₂
  linarith only [h₁,h₂]

end BandGap

end Directions
