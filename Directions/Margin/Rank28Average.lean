module

public import Directions.Margin.Rank28Sheet

/-!
# Evaluation of the nonnegative shifted cosine over all slices
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ComplexConjugate

namespace Directions.Rank28

open Trace Trace.SampleScreen Trace.CutKernel Trace.Chord Trace.LayerBridge BandGap Mantle

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {B : ℝ × ℝ → Measure ℝ} [∀ z, IsFiniteMeasure (B z)]
    {θ : Measure (ℝ × ℝ)}

theorem sheet_price_meas (hb : Measurable B) :
    Measurable (fun p : Trace.Chord.Pair => atomPrice (B p.1) p.2) :=
  Measurable.ite (jump_meas (B:=fun p : Trace.Chord.Pair => B p.1)
    (hb.comp measurable_fst) measurable_snd.snd) measurable_const measurable_const

theorem sheet_weight_meas (hb : Measurable B) :
    Measurable (fun p : Trace.Chord.Pair => weight (B p.1) p.2) := by
  have hx := mark_meas (B:=fun p : Trace.Chord.Pair => B p.1)
    (hb.comp measurable_fst) measurable_snd.fst
  have hy := mark_meas (B:=fun p : Trace.Chord.Pair => B p.1)
    (hb.comp measurable_fst) measurable_snd.snd
  unfold weight pair
  fun_prop

theorem zero_on_sheets (hb : Measurable B) (ha : pairSlopes μ ≪ volume)
    (hn : NoReconstruction μ) (hs : Sheet μ B θ) :
    ∀ᵐ z ∂θ, (∫⁻ p, atomPrice (B z) p * ENNReal.ofReal (len p) ∂(B z).prod (B z)) = 0 := by
  have h := hs _ (sheet_price_meas hb)
  rw [price_zero hb ha hn] at h
  have hm := variable_integral_meas (measurable_square hb) ((sheet_price_meas hb).mul jacobian_meas)
  exact (lintegral_eq_zero_iff hm).mp h.symm

theorem average (hb : Measurable B) (ha : pairSlopes μ ≪ volume)
    (hn : NoReconstruction μ) (hs : Sheet μ B θ) (hi : ∀ᵐ z ∂θ, Integrable id (B z)) :
    (∫⁻ e, weight (B (key e).1) (key e).2 ∂μ.prod μ) = ENNReal.ofReal (2/3) := by
  have h₁ := hs _ (sheet_weight_meas hb)
  have h₂ := hs (fun _ => 1) measurable_const
  simp only [lintegral_const,measure_univ,one_mul] at h₂
  have hm : Measurable (fun z => ∫⁻ p, ENNReal.ofReal (len p) ∂(B z).prod (B z)) :=
    variable_integral_meas (measurable_square hb) jacobian_meas
  refine h₁.trans ?_
  calc
    _ = ∫⁻ z, ENNReal.ofReal (2/3) * (∫⁻ p, ENNReal.ofReal (len p) ∂(B z).prod (B z)) ∂θ := by
      apply lintegral_congr_ae
      filter_upwards [zero_on_sheets hb ha hn hs,hi] with z hz hi'
      exact weighted_or_zero hi' hz
    _ = ENNReal.ofReal (2/3) := by rw [lintegral_const_mul _ hm,← h₂,mul_one]

end Directions.Rank28
