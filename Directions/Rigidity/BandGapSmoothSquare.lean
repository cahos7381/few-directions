module

public import Directions.Rigidity.BandGapSmoothPartial

/-!
# Smooth witnesses with fixed mass in regions of arbitrarily small gradient
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {z w h a b x y p : ℂ} {r R A B C D M δ ε d : ℝ}
variable {E : Set ℂ}

variable {K : Set ℂ}


theorem smooth_mass_eventually [IsFiniteMeasure μ] (hk : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (hc : IsClosed E) (hn : E.Nonempty) (hl : uniformLight μ E) (hz : ∀ z : ℂ, LogRegular μ z)
    (hm : ∀ p ∈ E, ∀ z : ℂ, planeLog μ p ≤ planeLog μ z)
    (hb : ∀ y ∈ E, ‖y‖ ≤ B) (hr : B < R) (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let U := softPotential μ (s ε E)
      2 * diskArea * μ.real E ≤ ∫ z in Wolff.Q R ∩
        {z | |Wolff.dx U z| < δ ∧ |Wolff.dy U z| < δ}, Wolff.lap U z := by
  filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr hr),soft_uniform_small hc hn hl hz hm hδ]
    with ε he hs
  have hr' : B + ε ≤ R := by linarith only [he.2]
  exact potential_lap_small hk hμ he.1 hc.measurableSet hb hr' hs

theorem smooth_mass_witness [IsFiniteMeasure μ] (hk : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (hc : IsClosed E) (hn : E.Nonempty) (hl : uniformLight μ E) (hz : ∀ z : ℂ, LogRegular μ z)
    (hm : ∀ p ∈ E, ∀ z : ℂ, planeLog μ p ≤ planeLog μ z)
    (hb : ∀ y ∈ E, ‖y‖ ≤ B) (hr : B < R) :
    ∃ M : ℝ, 0 < M ∧ ∀ δ : ℝ, 0 < δ → ∃ u : ℂ → ℝ, ContDiff ℝ 2 u ∧
      (∀ z : ℂ, 0 ≤ Wolff.lap u z) ∧
      (∀ z : ℂ, |Wolff.dx u z| ≤ M) ∧ (∀ z : ℂ, |Wolff.dy u z| ≤ M) ∧
      Integrable (Wolff.lap u) ∧ (∫ z, Wolff.lap u z) = 2 * diskArea * μ.real Set.univ ∧
      2 * diskArea * μ.real E ≤ ∫ z in Wolff.Q R ∩
        {z | |Wolff.dx u z| < δ ∧ |Wolff.dy u z| < δ}, Wolff.lap u z := by
  obtain ⟨M,hM,hb'⟩ := smooth_uniform_bound hk hμ hc hn hl hz hm
  refine ⟨M,hM,fun δ hδ => ?_⟩
  obtain ⟨ε,he,hmass⟩ := (eventually_mem_nhdsWithin.and
    (smooth_mass_eventually hk hμ hc hn hl hz hm hb hr hδ)).exists
  change 0 < ε at he
  have ht := variable_continuous ε E
  have hp := soft_radius_pos he E
  exact ⟨softPotential μ (s ε E), softPotential_contDiff hk hμ ht hp,
    softPotential_lap_nonneg hk hμ ht hp, (hb' ε he).1, (hb' ε he).2,
    potential_lap_integrable hk hμ ht hp, potential_lap_total hk hμ ht hp, hmass⟩

end BandGap

end Directions
