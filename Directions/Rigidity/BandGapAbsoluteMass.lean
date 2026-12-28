module

public import Directions.Rigidity.BandGapAbsoluteCompact

/-!
# Absolute continuity of every positive-separation pair distribution
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ : Measure ℂ} {γ β : Measure ℝ}
variable {A K : Set ℂ} {G : Set ℝ} {p q z : ℂ}
variable {g : ℂ → ℝ} {v w r s t u c d D ε a B M e x y : ℝ}

variable {S T : Set ℝ}


theorem distant_null_mass [IsProbabilityMeasure μ] [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hK : IsCompact K) (hB : ∀ p ∈ K, |p.re| ≤ B)
    (hv : ∀ p ∈ K, μ.map (slope p) ≤ γ)
    (ha : 0 < a) (hc : c ≤ 1) (hc₀ : 0 < c) (hc' : 2*B*c ≤ a)
    (hf : ∀ᵐ e ∂distantSlopes μ K a, FlatAngle γ e)
    (hs : MeasurableSet S) (hz : volume S = 0) (he : 0 < ε) :
    (distantSlopes μ K a).real S ≤ ε * γ.real Set.univ / c := by
  have := distant_finite μ K a
  have h₀ : 0 ≤ ε * γ.real Set.univ / c :=
    div_nonneg (mul_nonneg he.le measureReal_nonneg) hc₀.le
  have h₁ : S ≤ᵐ[distantSlopes μ K a] ⋃ q, uniformDirections μ γ K a ε S q := by
    filter_upwards [hf] with e hfe hse
    exact uniform_directions_cover μ hK a he hse hfe
  apply ENNReal.toReal_le_of_le_ofReal h₀
  refine (measure_mono_ae h₁).trans ?_
  rw [(uniform_directions_directed μ γ K a ε S).measure_iUnion]
  apply iSup_le
  intro q
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) h₀).mpr
    (uniform_mass_le hK hB hv ha hc hc₀ hc' hs hz he q)

theorem distant_absolute [IsProbabilityMeasure μ] [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hK : IsCompact K) (hB : ∀ p ∈ K, |p.re| ≤ B)
    (hv : ∀ p ∈ K, μ.map (slope p) ≤ γ)
    (ha : 0 < a) (hc : c ≤ 1) (hc₀ : 0 < c) (hc' : 2*B*c ≤ a)
    (hf : ∀ᵐ e ∂distantSlopes μ K a, FlatAngle γ e) :
    distantSlopes μ K a ≪ volume := by
  have := distant_finite μ K a
  apply Measure.AbsolutelyContinuous.mk
  intro S hs hz
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  have ht := ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const (γ.real Set.univ)).div_const c
  rw [zero_mul,zero_div] at ht
  refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_) measureReal_nonneg
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact distant_null_mass hK hB hv ha hc hc₀ hc' hf hs hz he

end BandGap

end Directions
