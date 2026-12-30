module

public import Addenda.Limits.BandGapTraceLogNormalize

/-!
# Trace laws give zero mass to every Borel set of logarithmic capacity zero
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


/-- Every probability carried by a compact subset has infinite singular
logarithmic energy. On a compact support the positive logarithmic part
is bounded, so this is the zero-capacity criterion. -/
def logPolar (S : Set ℂ) : Prop :=
  ∀ T ⊆ S, IsCompact T → ∀ ν : Measure ℂ, IsProbabilityMeasure ν →
    (∀ᵐ w ∂ν, w ∈ T) → (∫⁻ c, negativeLogMass ν c ∂ν) = ⊤

theorem trace_positive_target [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hf : Measurable f)
    (hs : MeasurableSet S) (hp : 0 < (μ.restrict (traceSites μ f)).map f S) :
    ∃ T ⊆ S, IsCompact T ∧ ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧
      (∀ᵐ w ∂ν, w ∈ T) ∧
      (∃ H : ℝ≥0∞, H ≠ ⊤ ∧ ∀ c : ℂ, negativeLogMass ν c ≤ H) ∧
      (∫⁻ c, negativeLogMass ν c ∂ν) ≠ ⊤ := by
  obtain ⟨T,hT,hc,hm,_⟩ := trimmed hs hp (ae_of_all _ fun _ => True.intro)
  obtain ⟨ν,hν,ht,H,hH,hh⟩ := trace_compact_probability hk hμ hf hc.measurableSet hm
  refine ⟨T,hT,hc,ν,hν,ht,⟨H,hH,hh⟩,?_⟩
  refine ne_top_of_le_ne_top ?_ (lintegral_mono (g := fun _ => H) hh)
  rw [lintegral_const,measure_univ,mul_one]
  exact hH

theorem trace_polar_null [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hf : Measurable f)
    (hs : MeasurableSet S) (hp : logPolar S) :
    (μ.restrict (traceSites μ f)).map f S = 0 := by
  by_contra h
  obtain ⟨T,hT,hc,ν,hν,ht,_,he⟩ := trace_positive_target hk hμ hf hs (pos_iff_ne_zero.mpr h)
  exact he (hp T hT hc ν hν ht)

theorem principal_polar_null [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hf : Measurable f)
    (hs : MeasurableSet S) (hp : logPolar S) :
    μ {p | ZeroLineDensity μ p ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 (f p)) ∧ f p ∈ S} = 0 := by
  have he := trace_polar_null hk hμ hf hs hp
  rw [Measure.map_apply hf hs,Measure.restrict_apply (hf hs)] at he
  refine measure_mono_null ?_ he
  exact fun _ h => ⟨h.2.2,mem_trace h.1 h.2.1⟩

end BandGap

end Directions
