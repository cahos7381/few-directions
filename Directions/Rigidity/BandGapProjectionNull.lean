module

public import Directions.Rigidity.BandGapProjectionEstimate

/-!
# A compact null set carrying uniform local estimates has small distant-pair mass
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


def SmallGapAt (μ : Measure ℂ) (γ : Measure ℝ) (K : Set ℂ) (a ε t e : ℝ) :=
  (∀ d : ℝ, 0 < d → d < t → FlatGap γ e d) ∧
    μ.real (partnerExtra K a e t) ≤ ε

theorem small_gap_mono [IsFiniteMeasure μ] (h : SmallGapAt μ γ K a ε t e) (hu : u ≤ t) :
    SmallGapAt μ γ K a ε u e :=
  ⟨fun d hd hdu => h.1 d hd (hdu.trans_le hu),
    (measureReal_mono (partner_extra_mono K a e hu)).trans h.2⟩

theorem distant_null_bound [IsProbabilityMeasure μ] [IsFiniteMeasure γ]
    (hK : IsCompact K) (hB : ∀ p ∈ K, |p.re| ≤ B)
    (hv : ∀ p ∈ K, μ.map (slope p) ≤ γ)
    (ha : 0 < a) (hc : c ≤ 1) (hc₀ : 0 < c) (hc' : 2*B*c ≤ a)
    (hg : IsCompact G) (hn : G.Nonempty) (hz : volume G = 0)
    (ht : 0 < t) (he : 0 ≤ ε) (hs : ∀ e ∈ G, SmallGapAt μ γ K a ε t e) :
    c * (distantSlopes μ K a).real G ≤ ε * γ.real Set.univ := by
  have := distant_finite μ K a
  have hx : ∀ᶠ D in 𝓝[>] (0:ℝ),
      GapEstimate ((distantSlopes μ K a).restrict G) γ G c 153 ε D := by
    filter_upwards [(eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with D hD
    refine distant_gap_estimate hK hB hv ha hc hc' hg hn
      (fun e he d hd hd' => (hs e he).1 d hd (hd'.trans_lt hD)) ?_
    exact fun e he => (small_gap_mono (hs e he) hD.le).2
  have hb : ∀ᵐ w ∂(distantSlopes μ K a).restrict G, w ∈ G :=
    ae_restrict_mem hg.measurableSet
  have hi := null_gap_bound hg.isClosed hn hz hb hc hc₀ (by norm_num) he hx
  rw [measureReal_def,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at hi
  exact hi

end BandGap

end Directions
