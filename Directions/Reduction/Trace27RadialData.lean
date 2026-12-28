module

public import Directions.Reduction.Trace27Canonical

/-!
# Radial probabilities and their centered derivative bounds
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace CutKernel

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {Λ : Measure ℝ} {R s l k : ℝ}

def radialRate (ρ : Measure (ℝ × ℝ)) (s : ℝ) :=
  rate ρ originSlope s univ

theorem radial_ae [IsFiniteMeasure ρ] (hr : 0 ≤ R) (hb : HorizontalBound ρ R)
    (h₀ : ∀ᵐ p ∂ρ, p.1 ≠ 0) :
    ∀ᵐ s : ℝ, 0 < radialRate ρ s → ∃ ν : Measure ℝ,
      IsProbabilityMeasure ν ∧ ν {0} = 0 ∧ RayData ρ s (radialRate ρ s) ν := by
  have hp : Measurable originSlope := by unfold originSlope; fun_prop
  filter_upwards [fiberData_ae hp hr hb,origin_null_ae hp hr hb h₀,valid_ae hp hr hb]
    with s hs hz hv
  intro hk
  let c := ((radialRate ρ s)⁻¹).toNNReal
  let ν := c • (fiberLaw R ρ originSlope s)
  have he (X : Set ℝ) :
      ν.real X = (radialRate ρ s)⁻¹ * (fiberLaw R ρ originSlope s).real X := by
    unfold ν c
    rw [measureReal_nnreal_smul_apply,Real.coe_toNNReal _ (by positivity)]
  refine ⟨ν,⟨?_⟩,?_,?_⟩
  · apply (ENNReal.toReal_eq_one_iff _).mp
    have hm : (fiberLaw R ρ originSlope s).real univ = radialRate ρ s := law_total hv
    exact (he univ).trans (by rw [hm,inv_mul_cancel₀ hk.ne'])
  · unfold ν
    rw [smul_apply,hz,smul_zero]
  · intro X hx
    rw [he,← mul_assoc, mul_inv_cancel₀ hk.ne',one_mul]
    exact hs X hx

def RadialBound (ρ : Measure (ℝ × ℝ)) (Λ : Measure ℝ) :=
  ∀ W : Set ℝ, MeasurableSet W → Λ.real W ≤ 3 / 2 * (slopeProjection ρ univ).real W

theorem density_ratio [IsFiniteMeasure ρ] [IsFiniteMeasure Λ]
    (ha : RadialBound ρ Λ) (hl : DensityAt Λ s l)
    (hk : DensityAt (slopeProjection ρ univ) s k) : l ≤ 3 / 2 * k := by
  have hl' := density_center hl (show (0:ℝ) < 1 by norm_num)
  have hk' := density_center hk (show (0:ℝ) < 1 by norm_num)
  rw [one_mul] at hl' hk'
  apply le_of_tendsto_of_tendsto hl' (hk'.const_mul (3/2))
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  change 0 < h at hh
  simp only [densityWindow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (ha _ measurableSet_Ioc) (by positivity)

theorem radial_ratio_ae [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] (ha : RadialBound ρ Λ) :
    ∀ᵐ s : ℝ, lineDensity Λ s ≤ 3 / 2 * radialRate ρ s := by
  filter_upwards [lineDensity_ae Λ,lineDensity_ae (slopeProjection ρ univ)] with s hl hk
  exact density_ratio ha hl hk

end CutKernel

end Trace
end Directions
