module

public import Directions.Reduction.Trace27Secant

/-!
# Removing the central puncture in transverse differentiation
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {γ Λ : Measure ℝ} {s b h l : ℝ}

theorem AwayTrace.extend [IsFiniteMeasure ρ] [IsFiniteMeasure γ]
    (ha : AwayTrace ρ s b γ) (hz : γ {0} = 0) (hc : ThinCore ρ s b) :
    OrdinarySlice ρ s b γ := by
  intro X hx
  rw [density_along hx.meas,Metric.tendsto_nhds]
  intro ε he
  have he' : 0 < ε/6 := by positivity
  obtain ⟨u,hu,hh⟩ := hc _ he'
  let t : PositiveRat := ⟨u,hu⟩
  have h₁ := horizon_inter_minus hx t
  have h₂ := horizon_inter_plus hx t
  have ht₁ := (density_along h₁.meas).mp (ha _ h₁ (away_minus t inter_subset_right)).2
  have ht₂ := (density_along h₂.meas).mp (ha _ h₂ (away_plus t inter_subset_right)).2
  have ht := (Metric.tendsto_nhds.mp (ht₁.add ht₂)) _ he'
  have hv := ENNReal.toReal_mono (by finiteness) (ha.core_bound hz t hh)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal he'.le] at hv
  have hv' : γ.real (centralIoc t) ≤ ε/6 + ε/6 := hv
  filter_upwards [ht,tendsto_abs_nhdsNE_zero.eventually hh,eventually_mem_nhdsWithin]
    with h herr hsmall hn
  change h ≠ 0 at hn
  change bandMass ρ s b (centralIoc t) |h| ≤ ε/6 at hsmall
  have ht' := div_le_div_of_nonneg_right
    (split_tails (γ := along ρ s b h) hx.meas t) (abs_nonneg h)
  rw [← abs_of_nonneg (abs_nonneg h), ← abs_div, abs_abs, sub_div, add_div] at ht'
  have hh' := ht'.trans (along_le_band (central_horizon t).meas hn)
  have hu' := (split_tails (γ := γ) hx.meas t).trans hv'
  rw [Real.dist_eq,abs_lt] at herr ⊢
  rw [abs_le] at hh' hu'
  constructor <;> linarith only [hsmall,he,herr.1,herr.2,hh'.1,hh'.2,hu'.1,hu'.2]

theorem across_origin [IsFiniteMeasure ρ] [IsFiniteMeasure Λ]
    (ho : ObservationBound ρ Λ) (hs : PlaneScreen ρ Λ) (hl : DensityAt Λ s l)
    (ha : AwayTrace ρ s b γ) (hz : γ {0} = 0) (hp : γ ({0} : Set ℝ)ᶜ ≠ 0) :
    IsFiniteMeasure γ ∧ OrdinarySlice ρ s b γ := by
  have hc := anchored_thin ho hs hl (ha.anchored hp)
  have hf := ha.finite hz hc
  exact ⟨hf,ha.extend hz hc⟩

end Trace
end Directions
