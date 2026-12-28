module

public import Directions.Margin.Rank28Exceptional

/-!
# Reading a common slice from either endpoint of a chord
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ComplexConjugate

namespace Directions.Rank28

open Trace Trace.SampleScreen Trace.CutKernel Trace.Chord Trace.LayerBridge BandGap Mantle

def key (e : ℂ × ℂ) : Trace.Chord.Pair := CutKernel.coordinates (pairFrame 0 e)

theorem key_meas : Measurable key := coordinates_meas.comp (frame_meas _)

theorem vertical_zero (z : ℂ) (h : z.re = 0) : chart (code z) = 0 := by
  have he : conj z = -z := by
    apply Complex.ext <;> simp [h]
  by_cases hn : z = 0
  · simp [hn,code,chart]
  rw [code,he,div_neg,div_self hn]
  simp [chart]

theorem slope_raw (p q : ℂ) : slope p q = rawDirection p q := by
  unfold slope
  rw [code_sub_swap]
  by_cases h : p.re=q.re
  · rw [vertical_zero _ (by simp [h]),rawDirection,h,sub_self,div_zero]
  rw [chart_slope (by simpa using sub_ne_zero.mpr h)]
  simp only [rawDirection,Complex.sub_im,Complex.sub_re]

theorem key_eq (p q : ℂ) :
    key (p,q) = ((slope p q,projection (slope p q) p),(p.re,q.re)) := by
  rw [key,CutKernel.coordinates,Trace.Chord.label,Trace.Chord.offset,frame_direction,slope_raw]
  simp only [axes,pairFrame,Prod.map,SampleScreen.axis,Complex.zero_re,Complex.zero_im,
    sub_zero,intercept,projection]
  ring_nf

theorem x_distinct {p q : ℂ} (h : slope p q ≠ 0) : p.re ≠ q.re := by
  intro he
  apply h
  rw [slope_raw,rawDirection,he,sub_self,div_zero]

theorem key_other {p q : ℂ} (h : slope p q ≠ 0) :
    projection (slope p q) p = projection (slope p q) q := by
  rw [slope_raw]
  exact equal_projection (x_distinct h)

variable {μ : Measure ℂ}

theorem ae_slopes (ha : pairSlopes μ ≪ volume)
    {G : Set ℝ} (hg : MeasurableSet G) (hz : volume Gᶜ = 0) :
    ∀ᵐ e ∂μ.prod μ, slope e.1 e.2 ∈ G := by
  have he := ha hz
  rw [pairSlopes,Measure.map_apply slope_joint_measurable hg.compl] at he
  exact ae_iff.mpr he

theorem ae_nonzero (ha : pairSlopes μ ≪ volume) :
    ∀ᵐ e ∂μ.prod μ, slope e.1 e.2 ≠ 0 :=
  ae_slopes ha (measurableSet_singleton (0:ℝ)).compl (by simp)

end Directions.Rank28
