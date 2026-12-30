module

public import Addenda.Limits.BandGapTraceError

/-!
# Compact approximation of any measurable trace set with prescribed small loss
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric Wolff
open scoped Topology ENNReal

variable {μ : Measure ℂ} {p z w x y c : ℂ} {r t d R M A δ ε : ℝ}
    {K E S T : Set ℂ} {f : ℂ → ℂ}


theorem trace_compact [IsFiniteMeasure μ] (hf : Measurable f)
    (hs : MeasurableSet S) (ht : S ⊆ traceSites μ f)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ E ⊆ S, IsCompact E ∧ μ (S \ E) ≤ η ∧ uniformLight μ E ∧ uniformTrace μ E f := by
  obtain ⟨T,_,hm,hb,hu⟩ := tendstoUniformlyOn_of_ae_tendsto
    (fun k => (trace_error_measurable μ hf k).stronglyMeasurable)
    (stronglyMeasurable_const (b := (0:ℝ))) hs (measure_ne_top μ S)
    (ae_of_all μ fun _ hx => trace_error_tends (ht hx)) (ENNReal.half_pos hη.ne')
  obtain ⟨E,he,hc,hd⟩ := (hs.diff hm).exists_isCompact_sdiff_lt
    (measure_ne_top μ (S \ T)) (ENNReal.half_pos hη.ne').ne'
  refine ⟨E,he.trans Set.sdiff_subset,hc,?_,trace_error_control (hu.mono he)⟩
  have hh : S \ E ⊆ T ∪ ((S \ T) \ E) := by
    intro x hx
    by_cases h : x ∈ T
    · exact Or.inl h
    exact Or.inr ⟨⟨hx.1,h⟩,hx.2⟩
  exact (measure_mono hh).trans ((measure_union_le _ _).trans
    ((add_le_add hb hd.le).trans_eq (ENNReal.add_halves η)))

theorem trace_piece [IsFiniteMeasure μ] (hf : Measurable f)
    (hs : MeasurableSet S) (ht : S ⊆ traceSites μ f) (hp : 0 < μ S) :
    ∃ E ⊆ S, IsCompact E ∧ 0 < μ E ∧ uniformLight μ E ∧ uniformTrace μ E f := by
  obtain ⟨E,he,hc,hb,hl,hu⟩ := trace_compact hf hs ht (ENNReal.half_pos hp.ne')
  refine ⟨E,he,hc,?_,hl,hu⟩
  apply pos_iff_ne_zero.mpr
  intro hn
  rw [measure_sdiff_null hn] at hb
  exact (ENNReal.half_lt_self hp.ne' (measure_ne_top μ S)).not_ge hb

end BandGap

end Directions
