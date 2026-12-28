module

public import Directions.Margin.Rank28NoJump

/-!
# The slope chart gives a complete disintegration of the pair law
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ComplexConjugate

namespace Directions.Rank28

open Trace Trace.SampleScreen Trace.CutKernel Trace.Chord Trace.LayerBridge BandGap Mantle

def Sheet (μ : Measure ℂ) (B : ℝ × ℝ → Measure ℝ) (θ : Measure (ℝ × ℝ)) : Prop :=
  ∀ Φ : Trace.Chord.Pair → ENNReal, Measurable Φ →
    (∫⁻ e, Φ (key e) ∂μ.prod μ) =
    ∫⁻ z, ∫⁻ x, Φ (z,x) * ENNReal.ofReal (len x) ∂(B z).prod (B z) ∂θ

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {σ : Measure ℝ} [IsFiniteMeasure σ] {R : ℝ} {G : Set ℝ}

theorem centered_pairs (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    (centered μ 0).prod (centered μ 0) = (μ.prod μ).map (pairFrame 0) :=
  Measure.map_prod_map _ _ (axis_continuous _).measurable (axis_continuous _).measurable

theorem full_chart (ha : pairSlopes μ ≪ volume)
    (hg : MeasurableSet G) (hz : volume Gᶜ = 0) :
    ((centered μ 0).prod (centered μ 0)).restrict (direction ⁻¹' G) =
      (centered μ 0).prod (centered μ 0) := by
  rw [centered_pairs]
  apply Measure.restrict_eq_self_of_ae_mem
  apply (ae_map_iff (frame_meas 0).aemeasurable (measurable_direction hg)).mpr
  filter_upwards [ae_slopes ha hg hz] with e he
  change direction (pairFrame 0 (e.1,e.2)) ∈ G
  rwa [frame_direction,← slope_raw]

theorem sheets (hr : 0 ≤ R) (hb : HorizontalBound (centered μ 0) R)
    (ho : ObservationBound (centered μ 0) σ) (ha : pairSlopes μ ≪ volume) :
    ∃ θ, Sheet μ (field (centered μ 0) R) θ ∧
      ∀ᵐ z ∂θ, Integrable id (field (centered μ 0) R z) := by
  obtain ⟨G,hg,hd,hz,hv⟩ := full_ac_domain σ
  refine ⟨parameterArea.restrict (admissible G),?_,?_⟩
  · intro Φ hf
    have he := edge_law hr hb ho hg hd hz Φ hf
    rw [full_chart ha hg hv,centered_pairs] at he
    have h := lintegral_map (hf.comp coordinates_meas) (frame_meas 0) (μ:=μ.prod μ)
    exact h.symm.trans he
  filter_upwards [ae_restrict_of_ae (s:=admissible G) (field_area hr hb)] with z hz'
  apply (integrable_const R).mono' measurable_id.aestronglyMeasurable
  filter_upwards [ordinary_box hz' hb] with x hx
  exact (Real.norm_eq_abs _).trans_le (abs_le.mpr hx)

end Directions.Rank28
