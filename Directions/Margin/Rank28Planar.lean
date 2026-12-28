module

public import Directions.Margin.Rank28Mark

/-!
# Universal minus one-third correlation of endpoint and direction labels
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ComplexConjugate

namespace Directions.Rank28

open Trace Trace.SampleScreen Trace.CutKernel Trace.Chord Trace.LayerBridge BandGap Mantle

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {B : ℝ × ℝ → Measure ℝ} [∀ z, IsFiniteMeasure (B z)]
    {θ : Measure (ℝ × ℝ)} {σ : Measure ℝ} [IsFiniteMeasure σ] {R : ℝ}

theorem planar_average (hb : Measurable B) (ha : pairSlopes μ ≪ volume)
    (hn : NoReconstruction μ) (hs : Sheet μ B θ) (hi : ∀ᵐ z ∂θ, Integrable id (B z)) :
    (∫ e, paired B e ∂μ.prod μ) = -(1/3) := by
  have hp : 0 ≤ᵐ[μ.prod μ] (fun e => 1 + paired B e) := by
    exact ae_of_all _ fun e => by
      change (0:ℝ) ≤ 1 + paired B e
      linarith [(abs_le.mp (paired_bound B e)).1]
  have hw : (∫⁻ e, ENNReal.ofReal (1+paired B e) ∂μ.prod μ) = ENNReal.ofReal (2/3) := by
    refine Eq.trans ?_ (average hb ha hn hs hi)
    apply lintegral_congr_ae
    filter_upwards [ae_nonzero ha] with e he
    exact congrArg (fun x => ENNReal.ofReal (1+x)) (paired_eq B he)
  have h : (∫ e, 1+paired B e ∂μ.prod μ) = 2/3 := by
    rw [integral_eq_lintegral_of_nonneg_ae hp (measurable_const.add
      (paired_meas hb)).aestronglyMeasurable,hw,ENNReal.toReal_ofReal (by norm_num)]
  rw [integral_add (integrable_const _) (paired_integrable μ hb),integral_const,
    probReal_univ,one_smul] at h
  linarith

/-- The same label can be read from an endpoint and the unoriented direction only. -/
theorem exists_planar (hr : 0 ≤ R) (hb : HorizontalBound (centered μ 0) R)
    (ho : ObservationBound (centered μ 0) σ) (ha : pairSlopes μ ≪ volume)
    (hn : NoReconstruction μ) :
    ∃ Z : ℂ × ℂ → ℂ, Measurable Z ∧ (∀ x, ‖Z x‖ = 1) ∧
      (∫ p, ∫ q, (Z (p,code (p-q)) * conj (Z (q,code (p-q)))).re ∂μ ∂μ) = -(1/3) := by
  obtain ⟨θ,hs,hi⟩ := sheets hr hb ho ha
  let B := field (centered μ 0) R
  have hm := field_meas (centered μ 0) R
  refine ⟨paint B,paint_meas hm,paint_norm B,?_⟩
  have h := planar_average hm ha hn hs hi
  rw [integral_prod _ (paired_integrable μ hm)] at h
  exact h

end Directions.Rank28
