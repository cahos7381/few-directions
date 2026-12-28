module

public import Directions.Rigidity.BandGapSlopesLaw

/-!
# The product disintegration on rectangles of observers, slopes and targets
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

variable {ν : Measure ℝ} {k : ℝ → ENNReal} {f : ℝ → ℝ} {I : XInterval}

variable {κ : ℂ × ℝ → Measure ℂ}

variable {F M : ℝ → ℝ}

variable {S T : Set ℝ} {U : Set ℂ}

variable {B : Set ℂ}


def targetSlopes (μ : Measure ℂ) (p : ℂ) (B : Set ℂ) :=
  (μ.restrict B).map (slope p)

theorem target_slopes_apply (μ : Measure ℂ) (p : ℂ) (B : Set ℂ) (hs : MeasurableSet S) :
    targetSlopes μ p B S = μ (slope p ⁻¹' S ∩ B) := by
  rw [targetSlopes,Measure.map_apply (slope_measurable p) hs,
    Measure.restrict_apply (slope_measurable p hs)]

theorem target_slopes_measurable (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hb : MeasurableSet B) (hs : MeasurableSet S) :
    Measurable (fun p => targetSlopes μ p B S) := by
  simp_rw [target_slopes_apply μ _ B hs]
  exact measurable_measure_prodMk_left
    ((slope_joint_measurable hs).inter (measurable_snd hb))

theorem target_product (μ : Measure ℂ) [IsFiniteMeasure μ] (U : Set ℂ)
    (hb : MeasurableSet B) (hs : MeasurableSet S) :
    μ.prod μ (slopeObservation ⁻¹' ((U ×ˢ S) ×ˢ B)) =
      ∫⁻ p in U, targetSlopes μ p B S ∂μ := by
  have he : slopeObservation ⁻¹' ((U ×ˢ S) ×ˢ B) =
      ((fun e : ℂ × ℂ => slope e.1 e.2) ⁻¹' S ∩ Prod.snd ⁻¹' B) ∩ (U ×ˢ Set.univ) := by
    ext e
    simp only [Set.mem_preimage,Set.mem_prod,slopeObservation,slopeData,
      Set.mem_inter_iff,Set.mem_univ,and_true]
    exact and_assoc.trans and_comm
  have hm := (slope_joint_measurable hs).inter (measurable_snd hb)
  rw [he,← Measure.restrict_apply hm,← Measure.prod_restrict,
    Measure.restrict_univ,Measure.prod_apply hm]
  simp_rw [target_slopes_apply μ _ B hs]
  rfl

theorem slope_rectangle [IsFiniteMeasure μ] [IsFiniteMeasure γ] (h : SlopeLaw μ γ κ)
    (hu : MeasurableSet U) (hb : MeasurableSet B) (hs : MeasurableSet S) :
    (∫⁻ p in U, targetSlopes μ p B S ∂μ) =
      ∫⁻ p in U, ∫⁻ v in S, κ (p,v) B ∂γ ∂μ := by
  have hm := (Measure.measurable_coe hb).comp (slope_law_measurable h)
  rw [← target_product μ U hb hs,slope_law_product h (hu.prod hs) hb]
  exact setLIntegral_prod _ hm.aemeasurable

end BandGap

end Directions
