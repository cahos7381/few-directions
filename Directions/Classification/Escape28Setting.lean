module

public import Directions.Classification.Escape28Turn

/-!
# Every allowed orientation supplies the full moving-cut hypotheses, for any bound
-/

@[expose] public section
noncomputable section

open Finset Complex MeasureTheory Filter
open scoped Classical Topology ENNReal ComplexConjugate

namespace Directions.BandGap.Escape28

open Wiring Wiring.Sectors Trace Trace.SampleScreen Slab
open Set Mantle Plex Frost Orchard Mast Sail Trace.LayerBridge Canopy Fekete Kinetic

variable {Q : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {B c M : ℝ}

/-- The active directions are absolutely continuous and the point law has zero
linear density almost everywhere. The ratio is not used in this step. -/
theorem Adapted.density (h : Adapted Q μ Λ M B c) :
    (∀ᵐ p ∂μ, ZeroLineDensity μ p) ∧ ∃ γ : Measure ℝ, IsFiniteMeasure γ ∧
      γ ≪ volume ∧ γ ≤ chartLaw Λ ∧ ObservationBound (centered μ 0) γ := by
  have := h.probability
  have := h.diffuse
  have := h.arc.finite
  have hv (p : ℂ) (hp : p ∈ live μ) : BandGap.visible μ p ≤ Λ :=
    OpenAngle28.visible_le (fun i => (h.regular i).gen) h.nonempty h.bounded h.limit h.arc.weak
      (live_accumulates h.nonempty h.limit hp)
  have hf := isFiniteMeasure_of_le Λ (active_le (μ := μ))
  let γ := activeSlopes μ Λ
  have hγ : IsFiniteMeasure γ := by unfold γ activeSlopes; infer_instance
  have hd : NullSingletonClass γ := OpenAngle28.diffuse_chart h.arc.unit h.line
  have h₁ (p) (hp : p ∈ live μ) : μ.map (slope p) ≤ γ := by
    rw [← visible_chart]
    exact Measure.map_mono (active_visibility hv p hp) chart_measurable
  have h₂ : pairSlopes μ ≤ γ := by
    rw [← pair_chart]
    exact Measure.map_mono (active_pair hv) chart_measurable
  have h₃ : γ ≪ pairSlopes μ := by
    rw [← pair_chart]
    exact (active_ac μ Λ).map chart_measurable
  have hx := x_diffuse_of_ray_null h.line
  have ha := OpenAngle28.ac_slopes hx h.graph h.cloud.compact h₁ h₃ h₂
  have hu' : γ ≤ chartLaw Λ := Measure.map_mono active_le chart_measurable
  obtain ⟨κ,hκ,_⟩ := slope_law_exists hx (bounded_real_lower h.cloud.compact) ((live_ae μ).mono h₁)
  exact ⟨slope_zero_line hx h.graph hκ h₃ ha,γ,hγ,ha,hu',OpenAngle28.observed h₁ 0⟩

theorem Adapted.surface (h : Adapted Q μ Λ M B c) (hz : ∀ᵐ p ∂μ, ZeroLineDensity μ p) :
    SurfaceClear μ := by
  have := h.probability
  refine jamison_clear_levels μ M 1 B h.cloud.pos h.cloud.exponent
    h.positive h.cloud.compact ?_ hz
  intro z r hr
  simpa only [Metric.ball,dist_eq_norm] using h.cloud.limit_disk hr z

theorem Adapted.screen (h : Adapted Q μ Λ M B c) (o : ℂ) :
    PlaneScreen (centered μ o) (chartLaw Λ) := by
  have := h.probability
  have := h.arc.finite
  have hn := axis_noLines h.line o
  exact plane_screen h.sequence (sample_bands h.limit h.nonempty hn)
    (sample_internal h.limit h.nonempty hn) (Sift.label_upper_limit h.regular h.arc.weak)

theorem Adapted.observation (h : Adapted Q μ Λ M B c) (o : ℂ) :
    ObservationBound (centered μ o) (chartLaw Λ) := by
  have := h.probability
  have := h.arc.finite
  have hn := axis_noLines h.line o
  exact sample_observation h.nonempty h.sequence (Sift.label_upper_limit h.regular h.arc.weak)
    (mask_sample h.limit h.nonempty hn) hn

theorem Adapted.ordinary (h : Adapted Q μ Λ M B c) (hn : ∀ᵐ d ∂Λ, d ≠ -1)
    (hc : SurfaceClear μ) : OrdinaryCuts μ (chartLaw Λ) univ := by
  have := h.probability
  have := h.arc.finite
  apply cloud_ordinary_global h.cloud h.positive (seen_bound (h.observation 0))
  intro K hK
  let W := B*K+B+1
  have hw : B*K+B<W := lt_add_one _
  refine ⟨W,W+1,hw,lt_add_one _,?_⟩
  intro q hq S T U hs ht hu hst hsu hM p F hf x hx t ht'
  have he := samples h.cloud h.positive h.arc (Eventually.of_forall h.regular) hn hs ht hu hst hsu
  have hx' : |x|<K-1 := abs_lt.mpr hx
  apply he.pencil hf hw ht'.1 (by linarith only [hx',ht'.2]) (mul_pos hq.1 hM)
    (by simpa using mul_lt_mul_of_pos_right hq.2 hM) hc
  exact capped_constant μ (hs.union ht).measurable (Ioo_subset_Icc_self hq)

theorem Adapted.horizontal (h : Adapted Q μ Λ M B c) (a : ℝ) :
    HorizontalBound (centered μ (a*I)) B := by
  apply (ae_map_iff (axis_continuous _).measurable.aemeasurable
    (measurableSet_le (show Measurable (fun z : ℝ × ℝ => |z.1|) by fun_prop)
      measurable_const)).mpr
  filter_upwards [h.cloud.compact] with p hp
  simpa [SampleScreen.axis] using (Complex.abs_re_le_norm p).trans hp

theorem Adapted.vertical (h : Adapted Q μ Λ M B c) :
    ∀ᵐ p ∂centered μ 0, |p.2| ≤ B := by
  apply (ae_map_iff (axis_continuous 0).measurable.aemeasurable
    (measurableSet_le (show Measurable (fun z : ℝ × ℝ => |z.2|) by fun_prop)
      measurable_const)).mpr
  filter_upwards [h.cloud.compact] with p hp
  simpa [SampleScreen.axis] using (Complex.abs_im_le_norm p).trans hp

theorem Adapted.setting (h : Adapted Q μ Λ M B c) (hn : ∀ᵐ d ∂Λ, d ≠ -1) :
    ∃ γ : Measure ℝ, IsFiniteMeasure γ ∧ Setting (centered μ 0) (chartLaw Λ) γ B := by
  have := h.probability
  have := h.arc.finite
  obtain ⟨hz,γ,hγ,ha,hb,ho⟩ := h.density
  have hc := h.surface hz
  have hv := axis_noLines h.line 0
  refine ⟨γ,hγ,h.positive.le,?_,h.vertical,hv.vertical,hv.oblique,ha,hb,ho,?_,?_,?_⟩
  · simpa using h.horizontal 0
  · intro a
    rw [Breeze.shifted]
    exact h.screen _
  · intro a
    rw [Breeze.shifted]
    exact h.observation _
  intro a
  rw [Breeze.shifted]
  exact ordinary_input h.positive.le (h.horizontal a) (h.screen _) (h.observation _)
    MeasurableSet.univ (h.ordinary hn hc)

end Directions.BandGap.Escape28
