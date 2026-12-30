module

public import Addenda.Limits.BandGapTraceFreeContinuous

/-!
# Truncate the source after choosing the smoothing scale and preserve the entire test set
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


theorem trace_log_bound_free [IsFiniteMeasure μ] (hc : IsCompact E)
    (hb : ∀ p ∈ E, ‖p‖ ≤ B) (hR : 0 < R) (hr : B < R) (hf : Measurable f)
    (hl : uniformLight μ E) (ht : uniformTrace μ E f)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ z, ‖softGradient μ ε E z‖ ≤ M)
    (hM : 0 < M+1+C) (hd : ‖c‖ ≤ C) (hδ : 0 < δ) :
    2 * diskArea * (∫ p in E, dampedNeg f c δ p ∂μ) ≤ halfBound R (M+1+C) := by
  have hh := half_pos hδ
  obtain ⟨ε,he,ha⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Set.Ioc 0 (R-B)
    from Ioc_mem_nhdsGT (sub_pos.mpr hr)).and (trace_gradient_ball hl ht hh)).exists
  obtain ⟨K,hk,hs,hq⟩ := soft_compact_approx μ hc he.1 (lt_min hh one_pos)
  have hμ : ∀ᵐ y ∂μ.restrict K, y ∈ K := ae_restrict_mem hk.measurableSet
  have hw (z : ℂ) : ‖softGradient (μ.restrict K) ε E z - softGradient μ ε E z‖ <
      min (δ/2) 1 := by rw [norm_sub_rev]; exact hq z
  have hv (p : ℂ) (hp : p ∈ E) (z : ℂ) (hz : z ∈ closedBall p ε) :
      ‖softGradient (μ.restrict K) ε E z - f p‖ < δ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (softGradient μ ε E z) _).trans_lt ?_
    exact (add_lt_add (lt_min_iff.mp (hw z)).1 (ha p hp z hz)).trans_eq (add_halves δ)
  have hg (z : ℂ) : ‖softGradient (μ.restrict K) ε E z‖ ≤ M+1 := by
    have h := norm_le_norm_sub_add (softGradient (μ.restrict K) ε E z) (softGradient μ ε E z)
    exact h.trans ((add_le_add (lt_min_iff.mp (hw z)).2.le (hm ε he.1 z)).trans_eq (add_comm _ _))
  have hu := trace_potential_smooth hk hμ he.1 E c
  have hbox := trace_bound_box hk hμ he.1 hg hd
  have hi := trace_log_weight hk hμ he.1 hδ hc.measurableSet hb
    (by linarith only [he.2] : B + ε ≤ R) hf hv c
  rw [Measure.restrict_restrict_of_subset hs] at hi
  refine hi.trans ?_
  exact weak_entropy hu hR hM (fun z _ => (hbox z).1) (fun z _ => (hbox z).2)
    (fun z _ => trace_potential_positive hk hμ he.1 E c z) hδ

end BandGap

end Directions
