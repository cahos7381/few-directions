module

public import Directions.Margin.Rank28Average

/-!
# The slice rank is measurable from each point and the common direction
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ComplexConjugate

namespace Directions.Rank28

open Trace Trace.SampleScreen Trace.CutKernel Trace.Chord Trace.LayerBridge BandGap Mantle

def address (p : ℂ × ℂ) : ℝ × ℝ := (chart p.2,projection (chart p.2) p.1)

def paint (B : ℝ × ℝ → Measure ℝ) (p : ℂ × ℂ) := mark (B (address p)) p.1.re

def paired (B : ℝ × ℝ → Measure ℝ) (e : ℂ × ℂ) :=
  (paint B (e.1,code (e.1-e.2))*conj (paint B (e.2,code (e.1-e.2)))).re

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {B : ℝ × ℝ → Measure ℝ} [∀ z, IsFiniteMeasure (B z)]

theorem paint_norm (B : ℝ × ℝ → Measure ℝ) (p : ℂ × ℂ) : ‖paint B p‖=1 := mark_norm _ _

theorem address_meas : Measurable address := by
  have := chart_measurable
  unfold address projection
  fun_prop

theorem paint_meas (hb : Measurable B) : Measurable (paint B) :=
  mark_meas (B:=fun p => B (address p)) (hb.comp address_meas) (by fun_prop)

theorem paired_meas (hb : Measurable B) : Measurable (paired B) := by
  have := paint_meas hb
  have := code_measurable
  unfold paired
  fun_prop

theorem paired_bound (B : ℝ × ℝ → Measure ℝ) (e : ℂ × ℂ) : |paired B e| ≤ 1 := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Complex.norm_conj,paint_norm,paint_norm,one_mul]

theorem paired_integrable (μ : Measure ℂ) [IsProbabilityMeasure μ] (hb : Measurable B) :
    Integrable (paired B) (μ.prod μ) := by
  apply (integrable_const (μ:=μ.prod μ) (1:ℝ)).mono' (paired_meas hb).aestronglyMeasurable
  exact ae_of_all _ fun e => (Real.norm_eq_abs _).trans_le (paired_bound B e)

theorem paired_eq (B : ℝ × ℝ → Measure ℝ) {p q : ℂ} (h : slope p q ≠ 0) :
    paired B (p,q) = pair (B (key (p,q)).1) (key (p,q)).2 := by
  have hc : chart (code (p-q)) = slope p q := by rw [slope,code_sub_swap]
  have h₁ : address (p,code (p-q))=(slope p q,projection (slope p q) p) := by
    simp only [address,hc]
  have h₂ : address (q,code (p-q))=(slope p q,projection (slope p q) p) := by
    simp only [address,hc,key_other h]
  simp only [paired,paint,h₁,h₂,pair,key_eq]

end Directions.Rank28
