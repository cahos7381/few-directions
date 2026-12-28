module

public import Directions.Rigidity.BandGapAbsolutePair

/-!
# Absolute continuity of the active angle law from all-scale tangents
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


theorem angular_absolute [IsProbabilityMeasure μ] [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hd : XDiffuse μ) (hK : IsCompact K) (hk : ∀ᵐ p ∂μ, p ∈ K)
    (hB : ∀ p ∈ K, |p.re| ≤ B) (hv : ∀ p ∈ K, μ.map (slope p) ≤ γ)
    (hf : ∀ᵐ e ∂γ, FlatAngle γ e)
    (ha : γ ≪ pairSlopes μ) (hp : pairSlopes μ ≤ γ) : γ ≪ volume := by
  apply ha.trans
  exact pair_absolute_of_distant hd hk (fun _ h₁ => distant_absolute_all hK hB hv
    ((Measure.absolutelyContinuous_of_le hp).ae_le hf) h₁)

theorem control_absolute [IsProbabilityMeasure μ] {κ : ℂ × ℝ → Measure ℂ}
    (h : SlopeControl μ γ κ) (hd : XDiffuse μ) (hb : ∀ᵐ p ∂μ, ‖p‖ ≤ B) :
    γ ≪ volume := by
  have := h.finite
  have := h.diffuse
  let K := live μ ∩ closedBall (0 : ℂ) B
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_left (live_closed μ)
  have hk : ∀ᵐ p ∂μ, p ∈ K := by
    filter_upwards [live_ae μ,hb] with p hp hb'
    exact ⟨hp,by simpa only [mem_closedBall,dist_zero_right] using hb'⟩
  have hB : ∀ p ∈ K, |p.re| ≤ B := by
    intro p hp
    exact (abs_re_le_norm p).trans (by simpa only [mem_closedBall,dist_zero_right] using hp.2)
  exact angular_absolute hd hK hk hB (fun p hp => h.support p hp.1) h.flat h.ac h.dominated

end BandGap

end Directions
