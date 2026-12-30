module

public import Directions.Rigidity.BandGapProjectionNull

/-!
# Controlling distant-pair directions by elementary projection-window covering
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

open BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ : Measure ℂ} {γ β : Measure ℝ}
variable {A K : Set ℂ} {G : Set ℝ} {p q z : ℂ}
variable {g : ℂ → ℝ} {v w r s t u c d D ε a B M e x y : ℝ}

theorem jamison_band_projection_long [IsFiniteMeasure μ] (hm : 0 ≤ M)
    (hs : ShortRows μ g A (a*d/4) (17*M)) (ha : 0 < a) (hd : 0 < d)
    (hu : d ≤ D) (y : ℝ) :
    μ.real {p | p ∈ A ∧ |g p-y| ≤ a*D} ≤ 153*D/d*M :=
  projection_long_bound hm hs ha hd hu y

theorem jamison_band_projection_extra (μ : Measure ℂ) [IsFiniteMeasure μ] (hK : IsCompact K)
    (a e : ℝ) :
    Tendsto (fun D => μ.real (partnerExtra K a e D)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  partner_extra_vanishes μ hK a e

theorem jamison_band_projection_short [IsFiniteMeasure μ] [IsFiniteMeasure γ]
    (hv : ∀ p ∈ K, μ.map (slope p) ≤ γ)
    (ha : 0 < a) (hd : 0 < d) (he : |v-e| = d) (hf : FlatGap γ e d) :
    ShortRows μ (lineHeight v) (partnerRegion K a e 0) (a*d/4) (17*window γ v (d/2)) :=
  partner_rows hv ha hd he hf

theorem jamison_band_projection_window [IsProbabilityMeasure μ] [IsFiniteMeasure γ]
    (hK : IsCompact K) (hB : ∀ p ∈ K, |p.re| ≤ B)
    (hv : ∀ p ∈ K, μ.map (slope p) ≤ γ)
    (ha : 0 < a) (hc : c ≤ 1) (hc' : 2*B*c ≤ a)
    (hd : 0 < d) (hu : d ≤ D) (he : |v-e| = d)
    (hf : FlatGap γ e d) (hs : μ.real (partnerExtra K a e D) ≤ ε) :
    window (distantSlopes μ K a) v (c*D) ≤
      153*D/d*window γ v (d/2) + ε*window γ v D :=
  distant_window hK hB hv ha hc hc' hd hu he hf hs

theorem jamison_band_projection_null [IsProbabilityMeasure μ] [IsFiniteMeasure γ]
    (hK : IsCompact K) (hB : ∀ p ∈ K, |p.re| ≤ B)
    (hv : ∀ p ∈ K, μ.map (slope p) ≤ γ)
    (ha : 0 < a) (hc : c ≤ 1) (hc₀ : 0 < c) (hc' : 2*B*c ≤ a)
    (hg : IsCompact G) (hn : G.Nonempty) (hz : volume G = 0)
    (ht : 0 < t) (he : 0 ≤ ε) (hs : ∀ e ∈ G, SmallGapAt μ γ K a ε t e) :
    c * (distantSlopes μ K a).real G ≤ ε * γ.real Set.univ :=
  distant_null_bound hK hB hv ha hc hc₀ hc' hg hn hz ht he hs

end Directions
