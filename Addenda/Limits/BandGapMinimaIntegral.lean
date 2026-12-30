module

public import Addenda.Limits.BandGapMinimaExtended

/-!
# A finite local linear bound makes the true logarithmic integral finite
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {p z w : ℂ} {r R A c e : ℝ} {K E S : Set ℂ}


theorem compact_max_log [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hr : 0 < r) (p : ℂ) :
    Integrable (fun y => Real.log (max r ‖p-y‖)) μ := by
  have hc : Continuous (fun y => Real.log (max r ‖p-y‖)) :=
    (continuous_const.max (continuous_const.sub continuous_id).norm).log
      (fun y => (hr.trans_le (le_max_left _ _)).ne')
  rw [← Measure.restrict_eq_self_of_ae_mem hμ]
  exact ContinuousOn.integrableOn_compact hk hc.continuousOn

theorem light_ring_integrable [IsFiniteMeasure μ] (h : lightUntil μ p A r)
    (hA : 0 ≤ A) (hr : 0 < r) : Integrable (ringLog p r) μ := by
  have hs := light_restrict h hA hr le_rfl
  have hi : IntegrableOn (ringLog p r) (closedBall p r) μ :=
    (Frost.cutoff_control (by fun_prop) (Frost.null_singleton hs one_pos) hs one_pos hr).1
  have he : (closedBall p r).indicator (ringLog p r) = ringLog p r := by
    ext w
    by_cases hw : w ∈ closedBall p r
    · exact Set.indicator_of_mem hw _
    rw [Set.indicator_of_notMem hw]
    rw [mem_closedBall,dist_eq_norm',not_le] at hw
    rw [ringLog,max_eq_right hw.le,sub_self]
  exact he ▸ hi.integrable_indicator measurableSet_closedBall

theorem light_null_point [IsFiniteMeasure μ] (h : lightUntil μ p A r)
    (hA : 0 ≤ A) (hr : 0 < r) : μ {p} = 0 := by
  have hs := light_restrict h hA hr le_rfl
  have hn := ae_iff.mp (Frost.null_singleton hs one_pos)
  rw [Measure.restrict_apply' measurableSet_closedBall] at hn
  refine measure_mono_null ?_ hn
  intro y hy
  obtain rfl := Set.mem_singleton_iff.mp hy
  exact ⟨by simp,mem_closedBall_self hr.le⟩

theorem regular_of_light [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (h : lightUntil μ p A r)
    (hA : 0 ≤ A) (hr : 0 < r) : LogRegular μ p := by
  refine ⟨light_null_point h hA hr,?_⟩
  have he := (compact_max_log hk hμ hr p).sub (light_ring_integrable h hA hr)
  exact he.congr (ae_of_all _ fun y => sub_sub_cancel _ _)

theorem regular_of_zero_density [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (ht : ZeroLineDensity μ p) : LogRegular μ p := by
  obtain ⟨r,hr,h⟩ := light_eventually ht one_pos
  exact regular_of_light hk hμ h zero_le_one hr

theorem regular_of_thin_minimum [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hm : globalMinimum μ p) (ht : ZeroLineDensity μ p) :
    ∀ z, LogRegular μ z := by
  exact all_regular_of_minimum hm (regular_of_zero_density hk hμ ht)

end BandGap

end Directions
