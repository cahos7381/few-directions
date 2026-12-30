module

public import Addenda.Limits.BandGapTraceFreeMain

/-!
# Borel principal-value fibres and the vanishing of polar preimages for general finite measures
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


theorem principal_target_eq (μ : Measure ℂ) [IsFiniteMeasure μ] (T : Set ℂ) :
    {p | ZeroLineDensity μ p ∧ ∃ c ∈ T,
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} =
        traceValue μ ⁻¹' T ∩ traceSites μ (traceValue μ) := by
  ext p
  constructor
  · rintro ⟨hd,c,hc,ht⟩
    exact ⟨show traceValue μ p ∈ T by rwa [trace_value_eq ht],trace_value_mem hd ht⟩
  rintro ⟨hc,hs⟩
  obtain ⟨hd,ht⟩ := trace_iff_principal.mp hs
  exact ⟨hd,_,hc,ht⟩

theorem principal_target_measurable (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hs : MeasurableSet T) : MeasurableSet {p | ZeroLineDensity μ p ∧ ∃ c ∈ T,
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} := by
  rw [principal_target_eq]
  exact (trace_value_measurable μ hs).inter (trace_measurable μ (trace_value_measurable μ))

theorem principal_polar_preimage_free (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hs : MeasurableSet T) (hp : logPolar T) :
    μ {p | ZeroLineDensity μ p ∧ ∃ c ∈ T,
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} = 0 := by
  by_contra h
  have hh : ∀ p ∈ {p | ZeroLineDensity μ p ∧ ∃ c ∈ T,
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)}, ZeroLineDensity μ p ∧
      ∃ c : ℂ, Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c) := by
    rintro p ⟨hd,c,_,ht⟩
    exact ⟨hd,c,ht⟩
  obtain ⟨L,hl,hq,hv⟩ := principal_image_nonpolar_free
    (principal_target_measurable μ hs) (pos_iff_ne_zero.mpr h) hh
  have he : L ⊆ T := by
    intro c hc
    obtain ⟨p,⟨_,d,hd,hu⟩,ht⟩ := hv c hc
    rwa [tendsto_nhds_unique ht hu]
  exact hq (fun K hk => hp K (hk.trans he))

theorem log_polar_singleton (c : ℂ) : logPolar {c} := by
  intro K hs _ ν hν hK
  have hc : ∀ᵐ w ∂ν, w = c := hK.mono fun _ h => hs h
  have he : negativeLogMass ν c = ⊤ := by
    unfold negativeLogMass
    refine (lintegral_congr_ae (g := fun _ => ⊤) ?_).trans ?_
    · filter_upwards [hc] with w hw
      simp [negativeLogKernel,hw]
    rw [lintegral_const,measure_univ,mul_one]
  refine (lintegral_congr_ae (g := fun _ => ⊤) ?_).trans ?_
  · filter_upwards [hc] with w hw
    rwa [hw]
  rw [lintegral_const,measure_univ,mul_one]

theorem principal_level_null_free (μ : Measure ℂ) [IsFiniteMeasure μ] (c : ℂ) :
    μ {p | ZeroLineDensity μ p ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} = 0 := by
  simpa only [Set.mem_singleton_iff,exists_eq_left] using
    principal_polar_preimage_free μ (measurableSet_singleton c) (log_polar_singleton c)

end BandGap

end Directions
