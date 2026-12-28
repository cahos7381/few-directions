module

public import Directions.Margin.OpenAngle28View

/-!
# Absolute continuity and domination of all live slopes
-/

@[expose] public section
noncomputable section
open Finset Complex MeasureTheory Filter
open scoped Classical ComplexConjugate Topology ENNReal

namespace Directions.OpenAngle28

open BandGap Wiring Wiring.Sectors Trace Trace.SampleScreen

variable {Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {B c : ℝ}
variable {γ : Measure ℝ} {p : ℂ} {f : ℂ → ℝ} {φ : ℕ → ℕ}

theorem observed [IsFiniteMeasure γ] (h : ∀ p ∈ live μ, μ.map (slope p) ≤ γ) (o : ℂ) :
    ObservationBound (centered μ o) γ := by
  have hi : Function.Injective (SampleScreen.axis o) := by
    intro p q he
    obtain ⟨hx,hy⟩ := Prod.mk.inj he
    exact Complex.ext (sub_left_inj.mp hx) (sub_left_inj.mp hy)
  unfold ObservationBound centered
  apply ((axis_continuous o).measurableEmbedding hi).ae_map_iff.mpr
  filter_upwards [live_ae μ] with p hp
  have he : (centered μ o).map (slopeOf (SampleScreen.axis o p)) = μ.map (slope p) := by
    rw [centered,Measure.map_map (CutKernel.slope_meas _) (axis_continuous o).measurable]
    congr 1
    ext q
    exact (LayerBridge.frame_direction o p q).trans (Rank28.slope_raw p q).symm
  intro W hw
  have hm := h p hp W
  rw [← he,Measure.map_apply (CutKernel.slope_meas _) hw] at hm
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    ((measure_mono (show Trace.observed _ W ⊆ slopeOf (SampleScreen.axis o p) ⁻¹' W from
      fun _ h => h.2)).trans hm)

theorem bounded (hb : ∀ᵐ p ∂μ, ‖p‖ ≤ B) : HorizontalBound (centered μ 0) B := by
  apply (ae_map_iff (axis_continuous 0).measurable.aemeasurable
    (measurableSet_le (show Measurable (fun z : ℝ × ℝ => |z.1|) by fun_prop)
      measurable_const)).mpr
  filter_upwards [hb] with p hp
  simpa only [SampleScreen.axis,Complex.zero_re,sub_zero] using (abs_re_le_norm p).trans hp

theorem ac_slopes [IsProbabilityMeasure μ] [NullSingletonClass μ] [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hd : XDiffuse μ) (hn : NoReconstruction μ) (hb : ∀ᵐ p ∂μ, ‖p‖ ≤ B)
    (hv : ∀ p ∈ live μ, μ.map (slope p) ≤ γ) (ha : γ ≪ pairSlopes μ)
    (hp : pairSlopes μ ≤ γ) : γ ≪ volume := by
  have h₀ : ∀ᵐ p ∂μ, μ.map (slope p) ≤ γ := (live_ae μ).mono hv
  obtain ⟨κ,hl,_⟩ := slope_law_exists hd (bounded_real_lower hb) h₀
  let K := live μ ∩ Metric.closedBall (0:ℂ) B
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_left (live_closed μ)
  have hk : ∀ᵐ p ∂μ, p ∈ K := by
    filter_upwards [live_ae μ,hb] with p hp hb'
    exact ⟨hp,by simpa only [Metric.mem_closedBall,dist_zero_right] using hb'⟩
  have hB : ∀ p ∈ K, |p.re| ≤ B := by
    intro p hp
    exact (abs_re_le_norm p).trans (by simpa only [Metric.mem_closedBall,dist_zero_right] using hp.2)
  exact angular_absolute hd hK hk hB (fun p h => hv p h.1) (slope_flat hd hn hl ha) ha hp

end Directions.OpenAngle28
