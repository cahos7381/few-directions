module

public import Addenda.Limits.BandGapTraceLogLimit

/-!
# A genuine negative logarithmic integral bound on the pushforward measure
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


theorem damped_neg_fatou [IsFiniteMeasure μ] (hf : Measurable f)
    (hb : ∀ δ : ℝ, 0 < δ → (∫ p in E, dampedNeg f c δ p ∂μ) ≤ H) :
    negativeLogMass ((μ.restrict E).map f) c ≤ ENNReal.ofReal H := by
  let g := fun n p => ENNReal.ofReal (dampedNeg f c (tick n) p)
  have hg (n : ℕ) : Measurable (g n) := (damped_neg_measurable hf c _).ennreal_ofReal
  have he : (fun p => negativeLogKernel c (f p)) =
      fun p => liminf (fun n => g n p) atTop := by
    funext p
    exact (damped_neg_limit f c p).liminf_eq.symm
  rw [negativeLogMass,lintegral_map (negative_log_measurable c) hf]
  refine (lintegral_congr_ae (Filter.EventuallyEq.of_eq he)).trans_le
    ((lintegral_liminf_le hg).trans ?_)
  refine liminf_le_of_frequently_le ?_
  apply Eventually.frequently
  filter_upwards with n
  have hi := damped_neg_integrable (μ.restrict E) hf c (tick_pos n)
  change (∫⁻ p in E, ENNReal.ofReal (dampedNeg f c (tick n) p) ∂μ) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => neglog_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hb _ (tick_pos n))

theorem trace_log_local [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hc : IsCompact E) (hb : ∀ p ∈ E, ‖p‖ ≤ B)
    (hR : 0 < R) (hr : B < R) (hf : Measurable f)
    (hl : uniformLight μ E) (ht : uniformTrace μ E f)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ z, ‖softGradient μ ε E z‖ ≤ M)
    (hM : 0 < M+C) (hd : ‖c‖ ≤ C) :
    negativeLogMass ((μ.restrict E).map f) c ≤
      ENNReal.ofReal (halfBound R (M+C) / (2 * diskArea)) := by
  apply damped_neg_fatou hf
  intro δ hδ
  rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) disk_area_pos),mul_comm]
  exact trace_log_bound hk hμ hc hb hR hr hf hl ht hm hM hd hδ

end BandGap

end Directions
