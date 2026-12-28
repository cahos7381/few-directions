module

public import Directions.Rigidity.BandGapBalanceControlled

/-!
# Full-scale flat tangents from uncountably many sign-reversing scales
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {γ : Measure ℝ} {v w r s t u β c : ℝ}


theorem balanced_both [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hp : WindowPositive γ v) (hh : Tendsto (share γ v) (𝓝[>] 0) (𝓝 (1/2))) (b : Bool) :
    Tendsto (fun r => side γ v b r / window γ v r) (𝓝[>] 0) (𝓝 (1/2)) := by
  cases b
  · have he := (tendsto_const_nhds (x:=(1:ℝ))).sub hh
    rw [show (1:ℝ)-1/2=1/2 by norm_num] at he
    refine he.congr' ?_
    filter_upwards [hp] with r hr
    rw [share,← div_self hr.ne',← sub_div]
    congr 1
    linarith [window_split γ v r]
  exact hh

theorem signed_power_of_reflections [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hp : WindowPositive γ v) (hr : ¬ (Reflections (window γ v) (share γ v)).Countable) :
    ∃ β : ℝ, 0 ≤ β ∧ SignedPower γ v β := by
  obtain ⟨β,hb,hscale⟩ := powers_of_reflections hp (window_mono γ v) hr
  have hh := balance_of_reflections hp (window_mono γ v) (share_controlled γ v) hr
  refine ⟨β,hb,hp,?_⟩
  intro t ht b
  have h₁ := (balanced_both hp hh b).comp (radius_change ht)
  have h₂ := scale_power_ratio hscale ht
  have h := h₁.mul h₂
  rw [show (1:ℝ)/2*t^β=t^β/2 by ring] at h
  refine h.congr' ?_
  filter_upwards [(radius_change ht).eventually hp] with r hpos
  exact div_mul_div_cancel₀ hpos.ne'

theorem flat_of_reflections [IsFiniteMeasure γ] [NullSingletonClass γ]
    (h : ∀ᵐ v ∂γ, WindowPositive γ v ∧
      ¬ (Reflections (window γ v) (share γ v)).Countable) : ∀ᵐ v ∂γ, FlatAngle γ v := by
  apply flat_of_signed_power
  filter_upwards [h] with v hv
  obtain ⟨β,_,hβ⟩ := signed_power_of_reflections hv.1 hv.2
  exact ⟨β,hβ⟩

end BandGap

end Directions
