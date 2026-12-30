module

public import Addenda.Limits.BandGapTraceLogEnergy

/-!
# A probability measure with uniformly bounded negative logarithmic potential on each positive target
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


theorem trace_normalize {ν : Measure ℂ} [IsFiniteMeasure ν] (hm : 0 < ν Set.univ)
    (hs : ∀ᵐ w ∂ν, w ∈ S)
    (hb : ∃ H : ℝ≥0∞, H ≠ ⊤ ∧ ∀ c : ℂ, negativeLogMass ν c ≤ H) :
    ∃ τ : Measure ℂ, IsProbabilityMeasure τ ∧ (∀ᵐ w ∂τ, w ∈ S) ∧
      ∃ H : ℝ≥0∞, H ≠ ⊤ ∧ ∀ c : ℂ, negativeLogMass τ c ≤ H := by
  obtain ⟨H,hH,hh⟩ := hb
  let a := (ν Set.univ)⁻¹
  have ha : a ≠ ⊤ := ENNReal.inv_ne_top.mpr hm.ne'
  refine ⟨a • ν,⟨?_⟩,?_,a*H,ENNReal.mul_ne_top ha hH,fun c => ?_⟩
  · rw [smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hm.ne' (measure_ne_top _ _)
  · rw [ae_iff,smul_apply,ae_iff.mp hs,smul_zero]
  rw [negativeLogMass,lintegral_smul_measure,smul_eq_mul]
  exact mul_le_mul_right (hh c) a

theorem trace_compact_probability [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hf : Measurable f)
    (hs : MeasurableSet S) (hp : 0 < (μ.restrict (traceSites μ f)).map f S) :
    ∃ τ : Measure ℂ, IsProbabilityMeasure τ ∧ (∀ᵐ w ∂τ, w ∈ S) ∧
      ∃ H : ℝ≥0∞, H ≠ ⊤ ∧ ∀ c : ℂ, negativeLogMass τ c ≤ H := by
  rw [Measure.map_apply hf hs,Measure.restrict_apply (hf hs)] at hp
  obtain ⟨E,he,hc,hm,hl,ht⟩ := trace_piece hf
    ((hf hs).inter (trace_measurable μ hf)) Set.inter_subset_right hp
  apply trace_normalize _ _ (trace_log_global hk hμ hc hf hl ht)
  · rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,Measure.restrict_apply_univ]
    exact hm
  rw [ae_map_iff (p := fun w => w ∈ S) hf.aemeasurable hs]
  exact (ae_restrict_mem hc.measurableSet).mono fun _ h => (he h).1

end BandGap

end Directions
