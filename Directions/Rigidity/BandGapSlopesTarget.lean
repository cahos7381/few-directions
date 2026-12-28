module

public import Directions.Rigidity.BandGapSlopesRational

/-!
# Conditional target identities at almost every observer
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


theorem slope_target_set [IsFiniteMeasure μ] [IsFiniteMeasure γ] (h : SlopeLaw μ γ κ)
    (hb : MeasurableSet B) (hs : MeasurableSet S) :
    ∀ᵐ p ∂μ, targetSlopes μ p B S = (γ.withDensity (fun v => κ (p,v) B)) S := by
  simp_rw [withDensity_apply _ hs]
  have hm := (Measure.measurable_coe hb).comp (slope_law_measurable h)
  exact ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (target_slopes_measurable μ hb hs)
    (hm.lintegral_prod_right' (ν:=γ.restrict S)) (fun _ hu _ => slope_rectangle h hu hb hs)

theorem slope_target_ae [IsFiniteMeasure μ] [IsFiniteMeasure γ] (h : SlopeLaw μ γ κ)
    (hb : MeasurableSet B) :
    ∀ᵐ p ∂μ, targetSlopes μ p B = γ.withDensity (fun v => κ (p,v) B) := by
  have ht : ∀ᵐ p ∂μ, ∀ r : ℚ, targetSlopes μ p B (Set.Iic (r:ℝ)) =
      (γ.withDensity (fun v => κ (p,v) B)) (Set.Iic (r:ℝ)) :=
    ae_all_iff.mpr fun _ => slope_target_set h hb measurableSet_Iic
  filter_upwards [ht] with p hp
  have : IsFiniteMeasure (targetSlopes μ p B) := by unfold targetSlopes; infer_instance
  exact ext_rational_iic hp

theorem slope_tube_law [IsFiniteMeasure μ] [IsFiniteMeasure γ] (h : SlopeLaw μ γ κ) :
    ∀ᵐ p ∂μ, TubeLaw μ γ p κ :=
  ae_all_iff.mpr fun I => slope_target_ae h (x_tube_measurable I)

theorem slope_observer_ready [IsFiniteMeasure μ] [IsFiniteMeasure γ] [NullSingletonClass γ]
    (h : SlopeLaw μ γ κ) : ∀ᵐ u ∂μ.prod γ, ObserverReady μ γ κ u :=
  observer_ready_product (slope_law_measurable h) (slope_tube_law h)

end BandGap

end Directions
