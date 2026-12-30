module

public import Addenda.Limits.BandGapTraceBox

/-!
# No atom in the law of principal values at points of zero linear density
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


theorem sampled_level_null [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (c : ℂ) : μ (traceSites μ (fun _ => c)) = 0 := by
  by_contra hp
  obtain ⟨E,_,hc,hm,hl,ht⟩ := trace_piece measurable_const
    (trace_measurable μ (measurable_const (a := c))) (Set.Subset.refl _)
    (pos_iff_ne_zero.mpr hp)
  exact hm.ne' (compact_trace_constant hk hμ hc hl ht)

theorem principal_level_null [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (c : ℂ) :
    μ {p | ZeroLineDensity μ p ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} = 0 := by
  exact measure_mono_null (fun _ h => mem_trace h.1 h.2) (sampled_level_null hk hμ c)

theorem principal_level_ae [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (c : ℂ) :
    ∀ᵐ p ∂μ, ZeroLineDensity μ p →
      ¬Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (principal_level_null hk hμ c)]
    with p hp hd ht
  exact hp ⟨hd,ht⟩

theorem principal_trace_no_atoms [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hf : Measurable f)
    (ht : ∀ᵐ p ∂μ, ZeroLineDensity μ p ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 (f p))) :
    NullSingletonClass (μ.map f) := by
  constructor
  intro c
  rw [Measure.map_apply hf (measurableSet_singleton c)]
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [principal_level_ae hk hμ c,ht] with p hp h he
  exact hp h.1 ((show f p = c from he) ▸ h.2)


theorem trace_restriction_no_atoms [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hf : Measurable f) :
    NullSingletonClass ((μ.restrict (traceSites μ f)).map f) := by
  constructor
  intro c
  rw [Measure.map_apply hf (measurableSet_singleton c),
    Measure.restrict_apply' (trace_measurable μ hf)]
  refine measure_mono_null ?_ (sampled_level_null hk hμ c)
  intro p hp
  have he : f p = c := hp.1
  have hu : Tendsto (fun n => sampledCauchy μ n p) atTop (𝓝 (f p)) := hp.2.2
  exact ⟨hp.2.1,he ▸ hu⟩

end BandGap

end Directions
