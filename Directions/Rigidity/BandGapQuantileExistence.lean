module

public import Directions.Rigidity.BandGapQuantileSlopes

/-!
# Construction of the full slope law from observer domination alone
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

variable {μ ρ σ : Measure ℂ} {p q z : ℂ} {x y l h : ℝ}

variable {L : ℝ} {κ : ℂ × ℝ → Measure ℂ}


theorem line_target_eq (h : OnSlope p v q) :
    lineTarget ((p,v),q.re) = q :=
  Complex.ext rfl (on_slope_eq h).symm

theorem endpoint_mark_ae [IsFiniteMeasure μ] (hd : XDiffuse μ) :
    markValue lineTarget ∘ endpointAbscissa =ᵐ[μ.prod μ] slopeObservation := by
  filter_upwards [slope_data_line_ae hd] with e he
  exact Prod.ext rfl (line_target_eq he)

theorem slope_law_exists [IsFiniteMeasure μ] [IsFiniteMeasure γ]
    (hd : XDiffuse μ) (hb : ∀ᵐ q ∂μ, L ≤ q.re)
    (h : ∀ᵐ p ∂μ, μ.map (slope p) ≤ γ) :
    ∃ κ, SlopeLaw μ γ κ ∧ ∀ u, κ u Set.univ ≤ 1 := by
  obtain ⟨κ,hκ,hm,he⟩ := bounded_real_disintegration
    (endpoint_bound h) (endpoint_lower hb) line_target_measurable
  refine ⟨κ,⟨fun u => ⟨(hκ u).trans_lt ENNReal.one_lt_top⟩,hm,?_⟩,hκ⟩
  intro E hE
  rw [← he E hE,Measure.map_apply endpoint_measurable ((mark_measurable line_target_measurable) hE),
    Set.preimage_preimage]
  exact measure_congr ((endpoint_mark_ae hd).symm.preimage E)

theorem slope_law_flat [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [IsFiniteMeasure γ] [NullSingletonClass γ] (hd : XDiffuse μ)
    (hn : NoReconstruction μ) (hb : ∀ᵐ q ∂μ, L ≤ q.re)
    (h : ∀ᵐ p ∂μ, μ.map (slope p) ≤ γ) (ha : γ ≪ pairSlopes μ) :
    ∀ᵐ v ∂γ, FlatAngle γ v := by
  obtain ⟨κ,hκ,_⟩ := slope_law_exists hd hb h
  exact slope_flat hd hn hκ ha

end BandGap

end Directions
