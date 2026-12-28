module

public import Directions.Rigidity.Trace27Restore

/-!
# Slicing the complex edge measure in a fixed slope chart
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace LayerBridge

open Filter Directions.Trace.Chord CutKernel SampleScreen Mantle
open scoped Topology Classical

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} {S T : Set ℂ}
    {G : Set ℝ} {o : ℂ} {s t x H : ℝ}

instance centered_finite (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) :
    IsFiniteMeasure (centered μ o) := by unfold centered; infer_instance

def row (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H s t : ℝ) :=
  field (centered μ o) H (s,t)

instance row_finite (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H s t : ℝ) :
    IsFiniteMeasure (row μ o H s t) := by unfold row; infer_instance

theorem row_meas (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H s : ℝ) :
    Measurable (row μ o H s) :=
  (field_meas _ _).comp (measurable_const.prodMk measurable_id)

abbrev Triple := ℝ × ℝ × ℝ

def recover (o : ℂ) (s : ℝ) (v : Triple) := restore o ((s,v.1),v.2)

theorem recover_meas (o : ℂ) (s : ℝ) : Measurable (recover o s) :=
  (restore_meas o).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

def edgeAt (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H s : ℝ) :=
  ((joinLaw volume (fun t => (row μ o H s t).prod (row μ o H s t))).withDensity
    (fun v => ENNReal.ofReal (len v.2))).map (recover o s)

theorem edgeAt_integral (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H s : ℝ)
    {Φ : ℂ × ℂ → ENNReal} (hf : Measurable Φ) :
    (∫⁻ w, Φ w ∂edgeAt μ o H s) =
    ∫⁻ t, ∫⁻ z, Φ (restore o ((s,t),z)) * ENNReal.ofReal (len z)
      ∂(row μ o H s t).prod (row μ o H s t) := by
  have hj : Measurable (fun v : Triple => ENNReal.ofReal (len v.2)) := by
    unfold len; fun_prop
  have hm : Measurable (fun v => Φ (recover o s v)) := hf.comp (recover_meas o s)
  rw [edgeAt,lintegral_map hf (recover_meas o s),
    lintegral_withDensity_eq_lintegral_mul _ hj hm,
    joinLaw_integral (measurable_square (row_meas μ o H s)) (hj.mul hm)]
  simp only [Pi.mul_apply,recover,mul_comm]

theorem edgeAt_apply (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H s : ℝ)
    {K : Set (ℂ × ℂ)} (hk : MeasurableSet K) :
    edgeAt μ o H s K =
    ∫⁻ t, ∫⁻ z, K.indicator (1 : ℂ × ℂ → ENNReal) (restore o ((s,t),z)) *
      ENNReal.ofReal (len z) ∂(row μ o H s t).prod (row μ o H s t) := by
  rw [← edgeAt_integral μ o H s (measurable_one.indicator hk),lintegral_indicator hk]
  simp

theorem jac_integral_meas (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H : ℝ)
    {K : Set (ℂ × ℂ)} (hk : MeasurableSet K) :
    Measurable (fun z : ℝ × ℝ =>
      ∫⁻ x, K.indicator (1 : ℂ × ℂ → ENNReal) (restore o (z,x)) *
        ENNReal.ofReal (len x) ∂(field (centered μ o) H z).prod (field (centered μ o) H z)) :=
  variable_integral_meas (measurable_square (field_meas _ _))
    (((measurable_one.indicator hk).comp (restore_meas o)).mul jacobian_meas)

theorem edgeAt_meas (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H : ℝ)
    {K : Set (ℂ × ℂ)} (hk : MeasurableSet K) :
    Measurable (fun s => edgeAt μ o H s K) := by
  simp_rw [edgeAt_apply μ o H _ hk]
  exact (jac_integral_meas μ o H hk).lintegral_prod_right'

theorem slope_pair_disintegrate [IsFiniteMeasure σ] (hr : 0 ≤ H)
    (hp : HorizontalBound (centered μ o) H) (ho : ObservationBound (centered μ o) σ)
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hg : MeasurableSet G) (ha : σ.restrict G ≪ volume) (hz : (0:ℝ) ∉ G) :
    slopePair μ S T G = ∫⁻ s in G,edgeAt μ o H s (S ×ˢ T) := by
  have hk := hS.prod hT
  have h := slice_integral (ρ := centered μ o) H G
    (((measurable_one : Measurable (1 : ℂ × ℂ → ENNReal)).indicator hk).comp (restore_meas o))
  simp only [Function.comp_apply] at h
  rw [parameter_restrict G,lintegral_prod _ (jac_integral_meas μ o H hk).aemeasurable] at h
  simp_rw [edgeAt_apply μ o H _ hk]
  unfold row
  rw [slope_pair_event o hS hT hg hz,measure_decomposition hr hp ho hg ha hz,← h]
  simp_rw [← indicator_comp_right]
  rw [lintegral_indicator (restore_meas o hk)]
  simp

end LayerBridge

end Trace
end Directions
