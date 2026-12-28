module

public import Directions.Rigidity.BandGapProjectionSplit

/-!
# The local gap estimate for the actual distant-pair slope measure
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


theorem distant_window [IsProbabilityMeasure μ] [IsFiniteMeasure γ]
    (hK : IsCompact K) (hB : ∀ p ∈ K, |p.re| ≤ B)
    (hv : ∀ p ∈ K, μ.map (slope p) ≤ γ)
    (ha : 0 < a) (hc : c ≤ 1) (hc' : 2*B*c ≤ a)
    (hd : 0 < d) (hu : d ≤ D) (he : |v-e| = d)
    (hf : FlatGap γ e d) (hs : μ.real (partnerExtra K a e D) ≤ ε) :
    window (distantSlopes μ K a) v (c*D) ≤
      153*D/d*window γ v (d/2) + ε*window γ v D := by
  have hx := distant_split hB ha hc hc' (hd.trans_le hu) (he.trans_le hu)
  rw [window,← Real.closedBall_eq_Icc,measureReal_def,distant_apply _ _ _ measurableSet_closedBall]
  refine ((measureReal_mono (μ:=μ.prod μ) hx).trans (measureReal_union_le _ _)).trans ?_
  exact add_le_add (matched_mass hK hv ha hd hu he hf) (extra_pairs_mass hK hv hs v)

theorem distant_gap_estimate [IsProbabilityMeasure μ] [IsFiniteMeasure γ]
    (hK : IsCompact K) (hB : ∀ p ∈ K, |p.re| ≤ B)
    (hv : ∀ p ∈ K, μ.map (slope p) ≤ γ)
    (ha : 0 < a) (hc : c ≤ 1) (hc' : 2*B*c ≤ a)
    (hg : IsCompact G) (hn : G.Nonempty)
    (hf : ∀ e ∈ G, ∀ d : ℝ, 0 < d → d ≤ D → FlatGap γ e d)
    (hs : ∀ e ∈ G, μ.real (partnerExtra K a e D) ≤ ε) :
    GapEstimate ((distantSlopes μ K a).restrict G) γ G c 153 ε D := by
  intro v hd hu
  obtain ⟨e,h₁,h₂⟩ := hg.exists_infDist_eq_dist hn v
  have he : |v-e| = gapDist G v := (Real.dist_eq _ _).symm.trans h₂.symm
  refine le_trans ?_ (distant_window hK hB hv ha hc hc' hd hu he
    (hf e h₁ _ hd hu) (hs e h₁))
  have := distant_finite μ K a
  exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)

end BandGap

end Directions
