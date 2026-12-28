module

public import Directions.Rigidity.BandGapProjectionClosed

/-!
# The mass of approximate but non-exact partner points tends to zero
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


def partnerExtra (K : Set ℂ) (a e D : ℝ) :=
  partnerRegion K a e (2*D) \ partnerRegion K a e 0

theorem partner_extra_mono (K : Set ℂ) (a e : ℝ) : Monotone (partnerExtra K a e) :=
  fun _ _ h => Set.sdiff_subset_sdiff_left
    (partner_region_mono K a e (mul_le_mul_of_nonneg_left h (by norm_num)))

theorem partner_extra_measurable (hK : IsCompact K) (a e D : ℝ) :
    MeasurableSet (partnerExtra K a e D) :=
  (partner_region_closed hK a e _).measurableSet.diff
    (partner_region_closed hK a e _).measurableSet

theorem partner_extra_mass (μ : Measure ℂ) [IsFiniteMeasure μ] (hK : IsCompact K) (a D : ℝ) :
    Measurable (fun e => μ.real (partnerExtra K a e D)) :=
  (measurable_measure_prodMk_left (ν:=μ)
    ((partner_joint_closed hK a (2*D)).measurableSet.diff
      (partner_joint_closed hK a 0).measurableSet)).ennreal_toReal

theorem partner_extra_empty (hK : IsCompact K) (a e : ℝ) :
    (⋂ D > (0:ℝ), partnerExtra K a e D) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  intro p hp
  rw [Set.mem_iInter₂] at hp
  have hm : IsClosed {D : ℝ | p ∈ partnerRegion K a e (2*D)} :=
    partner_closed hK a continuous_const continuous_const (by fun_prop)
  have hz := hm.mem_of_tendsto (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    (by filter_upwards [self_mem_nhdsWithin] with D hD; exact (hp D hD).1)
  change p ∈ partnerRegion K a e (2*0) at hz
  rw [mul_zero] at hz
  exact (hp 1 (by norm_num)).2 hz

theorem partner_extra_vanishes (μ : Measure ℂ) [IsFiniteMeasure μ] (hK : IsCompact K)
    (a e : ℝ) :
    Tendsto (fun D => μ.real (partnerExtra K a e D)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := tendsto_measure_biInter_gt (μ:=μ) (a:=(0:ℝ))
    (fun t _ => (partner_extra_measurable hK a e t).nullMeasurableSet)
    (fun _ _ _ hst => partner_extra_mono K a e hst) ⟨1,by norm_num,measure_ne_top _ _⟩
  rw [partner_extra_empty hK,measure_empty] at h
  have hw := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at hw
  exact hw

end BandGap

end Directions
