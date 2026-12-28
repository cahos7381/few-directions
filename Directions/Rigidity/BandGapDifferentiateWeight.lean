module

public import Directions.Rigidity.BandGapDifferentiateSide

/-!
# Differentiating weighted angle measures on rational horizontal target intervals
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


theorem weighted_side_density [IsFiniteMeasure γ] [IsFiniteMeasure ν]
    (hk : Measurable k) (he : ν = γ.withDensity k) :
    ∀ᵐ v ∂γ, SideDensity γ v (fun i => side ν v i) (k v).toReal := by
  have hi := measure_ne_top ν Set.univ
  rw [he,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hi
  have hu := integrable_toReal_of_lintegral_ne_top hk.aemeasurable hi
  have hk' := ae_lt_top hk hi
  filter_upwards [integral_side_density hu] with v hv
  have ha : (fun i => side ν v i) =
      fun i r => ∫ x in halfInterval v i r, (k x).toReal ∂γ := by
    funext i r
    rw [side_eq,measureReal_def,he,withDensity_apply _ (half_interval_measurable _ _ _),
      integral_toReal hk.aemeasurable (ae_restrict_of_ae hk')]
  rw [ha]
  exact hv

theorem chart_measurable : Measurable chart :=
  measurable_im.div (measurable_const.add measurable_re)

theorem slope_joint_measurable : Measurable (fun e : ℂ × ℂ => slope e.1 e.2) :=
  chart_measurable.comp (measurable_snd.comp view_measurable)

theorem slope_measurable (p : ℂ) : Measurable (slope p) :=
  slope_joint_measurable.comp (measurable_const.prodMk measurable_id)

def tubeSlopes (μ : Measure ℂ) (p : ℂ) (I : XInterval) :=
  (μ.restrict (xTube I)).map (slope p)

theorem observer_side (μ : Measure ℂ) (p : ℂ) (I : XInterval) (v : ℝ) :
    observerWindow μ p I v = fun i => side (tubeSlopes μ p I) v i := by
  funext i r
  rw [observerWindow,side_eq,measureReal_def,measureReal_def,tubeSlopes,
    Measure.map_apply (slope_measurable p) (half_interval_measurable v i r),
    Measure.restrict_apply ((slope_measurable p) (half_interval_measurable _ _ _)),
    Set.inter_comm]

end BandGap

end Directions
