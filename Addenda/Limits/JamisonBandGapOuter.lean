module

public import Directions.Rigidity.BandGapOuterLimit

/-!
# The mass of a null angular set from local gap estimates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

open BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {γ β ν : Measure ℝ} {v w r s t u c d D ε K : ℝ}
variable {G : Set ℝ} {R H : ℝ → ℝ}


theorem jamison_band_gap_shell (γ : Measure ℝ) [IsFiniteMeasure γ] (G : Set ℝ) :
    Tendsto (fun D => γ.real (outerShell G D)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  outer_shell_vanishes γ G

theorem jamison_band_gap_integral [IsFiniteMeasure γ] [IsFiniteMeasure β]
    (hg : IsClosed G) (hn : G.Nonempty) (hz : volume G = 0)
    (hb : ∀ᵐ w ∂β, w ∈ G) (hc : c ≤ 1) (hc' : 0 < c) (hd : 0 < D)
    (hk : 0 ≤ K) (he : 0 ≤ ε) (hx : GapEstimate β γ G c K ε D) :
    c * β.real Set.univ ≤ 2*K * γ.real (outerShell G D) + ε * γ.real Set.univ :=
  gap_real_bound hg hn hz hb hc hc' hd hk he hx

theorem jamison_band_gap_bound [IsFiniteMeasure γ] [IsFiniteMeasure β]
    (hg : IsClosed G) (hn : G.Nonempty) (hz : volume G = 0)
    (hb : ∀ᵐ w ∂β, w ∈ G) (hc : c ≤ 1) (hc' : 0 < c)
    (hk : 0 ≤ K) (he : 0 ≤ ε)
    (hx : ∀ᶠ D in 𝓝[>] (0:ℝ), GapEstimate β γ G c K ε D) :
    c * β.real Set.univ ≤ ε * γ.real Set.univ :=
  null_gap_bound hg hn hz hb hc hc' hk he hx

end Directions
