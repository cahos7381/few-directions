module

public import Addenda.Limits.BandGapTraceNull
public import Addenda.Configurations.ShoreWeak
public import Addenda.Limits.BandGapMinimaParts

/-!
# Continuous cutoffs for the negative logarithm of a translated principal value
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


def dampedNeg (f : ℂ → ℂ) (c : ℂ) (δ : ℝ) (p : ℂ) : ℝ :=
  neglog (δ + ‖f p - c‖)

theorem damped_neg_measurable (hf : Measurable f) (c : ℂ) (δ : ℝ) :
    Measurable (dampedNeg f c δ) := by
  unfold dampedNeg neglog
  fun_prop

theorem damped_neg_bound (f : ℂ → ℂ) (c : ℂ) (hδ : 0 < δ) (p : ℂ) :
    ‖dampedNeg f c δ p‖ ≤ neglog δ := by
  rw [dampedNeg,Real.norm_eq_abs,abs_of_nonneg (neglog_nonneg _)]
  exact neglog_mono hδ (le_add_of_nonneg_right (norm_nonneg _))

theorem damped_neg_integrable (μ : Measure ℂ) [IsFiniteMeasure μ] (hf : Measurable f)
    (c : ℂ) (hδ : 0 < δ) : Integrable (dampedNeg f c δ) μ := by
  exact Integrable.of_bound (damped_neg_measurable hf c δ).aestronglyMeasurable _
    (ae_of_all _ (damped_neg_bound f c hδ))

theorem trace_log_point [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (he : 0 < ε) (hδ : 0 < δ)
    (h : ‖softGradient μ ε E z - f p‖ < δ) (c : ℂ) :
    let u := tracePotential μ ε E c
    dampedNeg f c δ p ≤ neglog (max δ (max |dx u z| |dy u z|)) := by
  intro u
  have hh := dist_triangle (softGradient μ ε E z) (f p) c
  simp only [dist_eq_norm] at hh
  apply neglog_mono (hδ.trans_le (le_max_left ..))
  refine max_le (le_add_of_nonneg_right (norm_nonneg _)) ?_
  exact (trace_potential_partial hk hμ he E c z).trans
    (hh.trans (add_le_add h.le le_rfl))

end BandGap

end Directions
