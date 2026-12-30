module

public import Addenda.Limits.BandGapTraceFreePolar

/-!
# Trace laws give zero mass to polar sets even for sources without compact support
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

theorem trace_compact_probability_free [IsFiniteMeasure μ] (hf : Measurable f)
    (hs : MeasurableSet S) (hp : 0 < (μ.restrict (traceSites μ f)).map f S) :
    ∃ τ : Measure ℂ, IsProbabilityMeasure τ ∧ (∀ᵐ w ∂τ, w ∈ S) ∧
      ∃ H : ℝ≥0∞, H ≠ ⊤ ∧ ∀ c : ℂ, negativeLogMass τ c ≤ H := by
  rw [Measure.map_apply hf hs,Measure.restrict_apply (hf hs)] at hp
  obtain ⟨E,he,hc,hm,hl,ht⟩ := trace_piece hf
    ((hf hs).inter (trace_measurable μ hf)) Set.inter_subset_right hp
  apply trace_normalize _ _ (trace_log_global_free hc hf hl ht)
  · rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,Measure.restrict_apply_univ]
    exact hm
  rw [ae_map_iff (p := fun w => w ∈ S) hf.aemeasurable hs]
  exact (ae_restrict_mem hc.measurableSet).mono fun _ h => (he h).1

theorem trace_positive_target_free [IsFiniteMeasure μ] (hf : Measurable f)
    (hs : MeasurableSet S) (hp : 0 < (μ.restrict (traceSites μ f)).map f S) :
    ∃ T ⊆ S, IsCompact T ∧ ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧
      (∀ᵐ w ∂ν, w ∈ T) ∧
      (∃ H : ℝ≥0∞, H ≠ ⊤ ∧ ∀ c : ℂ, negativeLogMass ν c ≤ H) ∧
      (∫⁻ c, negativeLogMass ν c ∂ν) ≠ ⊤ := by
  obtain ⟨T,hT,hc,hm,_⟩ := trimmed hs hp (ae_of_all _ fun _ => True.intro)
  obtain ⟨ν,hν,ht,H,hH,hh⟩ := trace_compact_probability_free hf hc.measurableSet hm
  refine ⟨T,hT,hc,ν,hν,ht,⟨H,hH,hh⟩,?_⟩
  refine ne_top_of_le_ne_top ?_ (lintegral_mono (g := fun _ => H) hh)
  rw [lintegral_const,measure_univ,mul_one]
  exact hH

theorem trace_polar_null_free [IsFiniteMeasure μ] (hf : Measurable f)
    (hs : MeasurableSet S) (hp : logPolar S) :
    (μ.restrict (traceSites μ f)).map f S = 0 := by
  by_contra h
  obtain ⟨T,hT,hc,ν,hν,ht,_,he⟩ := trace_positive_target_free hf hs (pos_iff_ne_zero.mpr h)
  exact he (hp T hT hc ν hν ht)

theorem trace_restriction_no_atoms_free (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hf : Measurable f) : NullSingletonClass ((μ.restrict (traceSites μ f)).map f) := by
  constructor
  exact fun c => trace_polar_null_free hf (measurableSet_singleton c) (log_polar_singleton c)

end BandGap

end Directions
