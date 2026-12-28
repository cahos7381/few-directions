module

public import Directions.Reduction.Trace27LabelUpper

/-!
# From a normalized sharp cloud and direction law to the centered obstruction
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace SampleScreen

open Filter Wiring BandGap CutKernel
open scoped Topology Classical

variable {Q : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {C α : ℝ}

theorem sharp_nonempty (h : SharpCloud Q μ C α) (i : ℕ) : (Q i).Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le (by decide) (h.large i))

theorem sharp_sequence (h : SharpCloud Q μ C α) : Sequence Q := by
  refine ⟨h.cloud.size,Eventually.of_forall fun i => ⟨h.regular i,Nat.zero_le _,?_,h.nochief i⟩⟩
  have hi := h.sharp i
  omega

theorem sharp_bound (h : SharpCloud Q μ C α) (o : ℂ) :
    HorizontalBound (centered μ o) (radius o) := by
  apply (ae_map_iff (axis_continuous o).measurable.aemeasurable
    (measurableSet_le (show Measurable (fun z : ℝ × ℝ => |z.1|) by fun_prop)
      measurable_const)).mpr
  filter_upwards [h.cloud.compact] with p hp
  exact (abs_sub p.re o.re).trans
    (add_le_add ((Complex.abs_re_le_norm p).trans hp) le_rfl)

theorem sharp_screen (h : SharpCloud Q μ C α) (hl : DirectionLaw Q Λ) (o : ℂ) :
    PlaneScreen (centered μ o) (chartLaw Λ) := by
  have := h.probability
  have := hl.finite
  have hn := axis_noLines h.line o
  exact plane_screen (sharp_sequence h) (sample_bands h.limit (sharp_nonempty h) hn)
    (sample_internal h.limit (sharp_nonempty h) hn) (label_upper h.regular hl)

theorem sharp_observation (h : SharpCloud Q μ C α) (hl : DirectionLaw Q Λ) (o : ℂ) :
    ObservationBound (centered μ o) (chartLaw Λ) := by
  have := h.probability
  have := hl.finite
  have hn := axis_noLines h.line o
  exact sample_observation (sharp_nonempty h) (sharp_sequence h) (label_upper h.regular hl)
    (mask_sample h.limit (sharp_nonempty h) hn) hn

theorem radial_chart (h : ∀ p d, μ (rayLine p d) = 0) (o : ℂ) :
    chartLaw (BandGap.visible μ o) = slopeProjection (centered μ o) univ := by
  have ht : Measurable originSlope := by unfold originSlope; fun_prop
  have hn := (axis_noLines h o).center.1
  have hp := ae_of_ae_map (axis_continuous o).measurable.aemeasurable hn
  rw [chartLaw,BandGap.visible,Measure.map_map chart_meas (visible_measurable o),
    slopeProjection,preimage_univ,Measure.restrict_univ,centered,
    Measure.map_map ht (axis_continuous o).measurable]
  apply Measure.map_congr
  filter_upwards [hp] with p hp'
  exact chart_slope (z := p-o) hp'

theorem radial_inequality [IsFiniteMeasure μ] (h : ∀ p d, μ (rayLine p d) = 0)
    (o : ℂ) (hc : Λ ≤ ENNReal.ofReal (3/2) • BandGap.visible μ o) :
    RadialBound (centered μ o) (chartLaw Λ) := by
  intro W hw
  rw [← radial_chart h o]
  unfold chartLaw Measure.real
  rw [Measure.map_apply chart_meas hw,Measure.map_apply chart_meas hw]
  have : IsFiniteMeasure (BandGap.visible μ o) := by unfold BandGap.visible; infer_instance
  apply (ENNReal.toReal_mono (by rw [smul_apply,smul_eq_mul]; finiteness) (hc (chart ⁻¹' W))).trans_eq
  rw [smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)]

theorem sharp_singularity (h : SharpCloud Q μ C α) (hl : DirectionLaw Q Λ)
    (o : ℂ) (hc : Λ ≤ ENNReal.ofReal (3/2) • BandGap.visible μ o)
    (hm : MatrixMinimum (centered μ o))
    (ht : CutInput (centered μ o) (chartLaw Λ) univ (radius o)) :
    chartLaw Λ ⟂ₘ volume := by
  have := h.probability
  have := hl.finite
  exact planar_singularity (radius_nonneg o) (sharp_bound h o)
    (sharp_screen h hl o) (sharp_observation h hl o) (axis_noLines h.line o).center
    hm (radial_inequality h.line o hc) ht

theorem sharp_contradiction (h : SharpCloud Q μ C α) (hl : DirectionLaw Q Λ)
    (o : ℂ) (hc : Λ ≤ ENNReal.ofReal (3/2) • BandGap.visible μ o)
    (hm : MatrixMinimum (centered μ o))
    (ht : CutInput (centered μ o) (chartLaw Λ) univ (radius o))
    (hn : ¬ chartLaw Λ ⟂ₘ volume) : False :=
  hn (sharp_singularity h hl o hc hm ht)

end SampleScreen

end Trace
end Directions
