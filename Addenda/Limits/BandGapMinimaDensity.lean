module

public import Addenda.Limits.BandGapMinimaUniform

/-!
# The actual limsup is positive at almost every global minimum
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {p z w : ℂ} {r R A c e : ℝ} {K E S : Set ℂ}


/-- The upper linear density, allowing the value infinity at atoms. -/
def upperLinearDensity (μ : Measure ℂ) (p : ℂ) : ℝ≥0∞ :=
  limsup (fun t : ℝ => μ (closedBall p t) / ENNReal.ofReal t) (𝓝[>] 0)

theorem upper_density_pos_iff [IsFiniteMeasure μ] :
    0 < upperLinearDensity μ p ↔ ¬ ZeroLineDensity μ p := by
  constructor
  · intro h ht
    have he := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at he
    have hn : Tendsto (fun t : ℝ => μ (closedBall p t) / ENNReal.ofReal t)
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
      refine he.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [ENNReal.ofReal_div_of_pos (show 0 < t from ht),
        measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact h.ne' hn.limsup_eq
  intro h
  by_contra hn
  apply h
  rw [ZeroLineDensity,Metric.tendsto_nhds]
  intro ε hε
  have he : upperLinearDensity μ p < ENNReal.ofReal ε :=
    (le_of_not_gt hn).trans_lt (ENNReal.ofReal_pos.mpr hε)
  have hs := eventually_lt_of_limsup_lt he
  filter_upwards [hs,self_mem_nhdsWithin] with t ht ht'
  have hp : 0 < t := ht'
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (div_nonneg measureReal_nonneg hp.le)]
  by_contra! hb
  apply ht.not_ge
  have hf := ENNReal.ofReal_le_ofReal hb
  rw [ENNReal.ofReal_div_of_pos hp,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hf
  exact hf

theorem global_minima_density [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) :
    ∀ᵐ p ∂μ, globalMinimum μ p → ¬ZeroLineDensity μ p := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (global_minima_thin_null hk hμ)]
    with p h hm ht
  exact h ⟨Wolff.mem_thin ht,hm⟩

theorem global_minima_upper [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) :
    ∀ᵐ p ∂μ, globalMinimum μ p → 0 < upperLinearDensity μ p := by
  exact (global_minima_density hk hμ).mono fun _ h hmin => upper_density_pos_iff.mpr (h hmin)

theorem regular_minima_density [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hz : ∀ z, LogRegular μ z) :
    ∀ᵐ p ∂μ, (∀ z, planeLog μ p ≤ planeLog μ z) → ¬ZeroLineDensity μ p := by
  exact (global_minima_density hk hμ).mono fun _ h hmin => h ((minimum_iff_plane hz).mpr hmin)

end BandGap

end Directions
