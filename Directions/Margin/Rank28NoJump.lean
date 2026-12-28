module

public import Directions.Margin.Rank28Key

/-!
# A jump at the target gives a measurable reconstruction graph
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ComplexConjugate

namespace Directions.Rank28

open Trace Trace.SampleScreen Trace.CutKernel Trace.Chord Trace.LayerBridge BandGap Mantle

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {B : ℝ × ℝ → Measure ℝ} [∀ z, IsFiniteMeasure (B z)]

def detected (B : ℝ × ℝ → Measure ℝ) (q : ℚ) :=
  {e : ℂ × ℂ | slope e.1 e.2 ≠ 0 ∧ witness (B (key e).1) e.2.re q}

theorem detected_meas (hb : Measurable B) (q : ℚ) : MeasurableSet (detected B q) :=
  (slope_joint_measurable (measurableSet_singleton _).compl).inter
    (witness_meas (B:=fun e => B (key e).1) (f:=fun e => e.2.re) (hb.comp key_meas.fst) (by fun_prop) q)

theorem detected_observable (q : ℚ) : Observable (detected B q) := by
  constructor
  · intro e he he'
    exact x_distinct he.1 (congrArg Complex.re he')
  intro e he f hf h₁ h₂
  have h : slope e.1 e.2 = slope f.1 f.2 := congrArg chart h₂
  have hk : (key e).1 = (key f).1 := by
    have hr (u : ℂ × ℂ) : (key u).1 = (slope u.1 u.2,projection (slope u.1 u.2) u.1) :=
      congrArg Prod.fst (key_eq u.1 u.2)
    rw [hr,hr,h,h₁]
  have hx := he.2
  rw [hk] at hx
  have hy := witness_unique hx hf.2
  apply Complex.ext hy
  have h₃ := key_other he.1
  have h₄ := key_other hf.1
  rw [h,h₁] at h₃
  have h₅ := h₃.symm.trans h₄
  unfold projection at h₅
  rw [hy] at h₅
  exact sub_right_inj.mp h₅

theorem targets_diffuse (hb : Measurable B) (ha : pairSlopes μ ≪ volume)
    (hn : NoReconstruction μ) :
    ∀ᵐ e ∂μ.prod μ, ¬ jump (B (key e).1) e.2.re := by
  have h (q : ℚ) : ∀ᵐ e ∂μ.prod μ, e ∉ detected B q := by
    have hz := observable_measurable hn (detected_meas hb q) (detected_observable q)
    simpa only [ae_iff,not_not,ofPred_mem_eq] using hz
  filter_upwards [ae_nonzero ha,ae_all_iff.mpr h] with e he hf hj
  obtain ⟨q,hq⟩ := has_witness hj
  exact hf q ⟨he,hq⟩

theorem price_zero (hb : Measurable B) (ha : pairSlopes μ ≪ volume)
    (hn : NoReconstruction μ) :
    (∫⁻ e, atomPrice (B (key e).1) (key e).2 ∂μ.prod μ) = 0 := by
  rw [← lintegral_zero (μ:=μ.prod μ)]
  apply lintegral_congr_ae
  filter_upwards [targets_diffuse hb ha hn] with e he
  have hy : (key e).2.2=e.2.re := congrArg (fun p => p.2.2) (key_eq e.1 e.2)
  simp only [atomPrice,hy,he,ite_false]

end Directions.Rank28
