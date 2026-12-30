module

public import Addenda.Limits.BandGapTraceLogGlobal

/-!
# Compactly carried trace laws with finite logarithmic energy and arbitrarily small loss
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


theorem trace_law_compact [IsFiniteMeasure μ] (hE : MeasurableSet E)
    (hf : Measurable f) (ht : uniformTrace μ E f) :
    ∃ S : Set ℂ, IsCompact S ∧ ∀ᵐ w ∂(μ.restrict E).map f, w ∈ S := by
  obtain ⟨B,_,hb⟩ := trace_bounded ht
  refine ⟨closedBall 0 B,isCompact_closedBall _ _,?_⟩
  rw [ae_map_iff (p := fun w => w ∈ closedBall (0:ℂ) B) hf.aemeasurable measurableSet_closedBall]
  filter_upwards [ae_restrict_mem hE] with p hp
  rw [mem_closedBall,dist_zero_right]
  exact hb p hp

theorem trace_law_regular [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hc : IsCompact E) (hf : Measurable f)
    (hl : uniformLight μ E) (ht : uniformTrace μ E f) (c : ℂ) :
    LogRegular ((μ.restrict E).map f) c := by
  obtain ⟨S,hS,hs⟩ := trace_law_compact hc.measurableSet hf ht
  obtain ⟨H,hH,hh⟩ := trace_log_global hk hμ hc hf hl ht
  exact (negative_finite_iff hS hs).mp (ne_top_of_le_ne_top hH (hh c))

theorem trace_law_energy [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hc : IsCompact E) (hf : Measurable f)
    (hl : uniformLight μ E) (ht : uniformTrace μ E f) :
    let ν := (μ.restrict E).map f
    (∫⁻ c, negativeLogMass ν c ∂ν) ≠ ⊤ := by
  intro ν
  obtain ⟨H,hH,hh⟩ := trace_log_global hk hμ hc hf hl ht
  refine ne_top_of_le_ne_top ?_ (lintegral_mono (g := fun _ => H) hh)
  rw [lintegral_const]
  exact ENNReal.mul_ne_top hH (measure_ne_top _ _)

theorem trace_large_log [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hf : Measurable f)
    (hs : MeasurableSet S) (ht : S ⊆ traceSites μ f)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ E ⊆ S, IsCompact E ∧ μ (S \ E) ≤ η ∧
      ∃ H : ℝ≥0∞, H ≠ ⊤ ∧ ∀ c : ℂ, negativeLogMass ((μ.restrict E).map f) c ≤ H := by
  obtain ⟨E,he,hc,hb,hl,hu⟩ := trace_compact hf hs ht hη
  exact ⟨E,he,hc,hb,trace_log_global hk hμ hc hf hl hu⟩

end BandGap

end Directions
