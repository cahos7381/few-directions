module

public import Directions.Margin.Rank28Weighted

/-!
# Measurable rank values and countable tests for a jump
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ComplexConjugate

namespace Directions.Rank28

open Trace Trace.SampleScreen Trace.CutKernel Trace.Chord Trace.LayerBridge BandGap Mantle

def jump (γ : Measure ℝ) (x : ℝ) : Prop := γ.real (Iio x) < γ.real (Iic x)
def witness (γ : Measure ℝ) (x : ℝ) (q : ℚ) : Prop :=
  γ.real (Iio x) < q ∧ (q : ℝ) < γ.real (Iic x)

variable {γ : Measure ℝ} [IsFiniteMeasure γ] {x y : ℝ} {q : ℚ}

theorem jump_at (h : γ {x} ≠ 0) : jump γ x := by
  have he : Iic x = Iio x ∪ {x} := by ext t; simp [le_iff_lt_or_eq]
  unfold jump
  rw [he,measureReal_union (by simp [Set.disjoint_singleton_right]) (measurableSet_singleton x)]
  exact lt_add_of_pos_right _ (ENNReal.toReal_pos h (measure_ne_top _ _))

omit [IsFiniteMeasure γ] in
theorem has_witness (h : jump γ x) : ∃ q : ℚ, witness γ x q := exists_rat_btwn h

theorem witness_unique (hx : witness γ x q) (hy : witness γ y q) : x=y := by
  have hs (u v : ℝ) (hu : witness γ u q) (hv : witness γ v q) : ¬ u < v := by
    intro h
    have hm := measureReal_mono (μ:=γ) (Iic_subset_Iio.mpr h)
    exact (not_lt.mpr hm) (hv.1.trans hu.2)
  exact le_antisymm (le_of_not_gt (hs _ _ hy hx)) (le_of_not_gt (hs _ _ hx hy))

section Measurable
variable {α : Type*} [MeasurableSpace α] {B : α → Measure ℝ}
    [∀ a, IsFiniteMeasure (B a)] {f : α → ℝ}

theorem closed_rank_meas (hb : Measurable B) (hf : Measurable f) :
    Measurable (fun a => (B a).real (Iic (f a))) := by
  let U := {p : α × ℝ | p.2 ≤ f p.1}
  have hu : MeasurableSet U := measurableSet_le measurable_snd (hf.comp measurable_fst)
  have h := variable_integral_meas hb
    ((measurable_one : Measurable (1 : α × ℝ → ENNReal)).indicator hu)
  have he (a : α) :
      (∫⁻ y, U.indicator (1 : α × ℝ → ENNReal) (a,y) ∂B a) = B a (Iic (f a)) := by
    change (∫⁻ y, (Iic (f a)).indicator (1 : ℝ → ENNReal) y ∂B a) = _
    rw [lintegral_indicator measurableSet_Iic]
    simp
  simp_rw [he] at h
  exact h.ennreal_toReal

theorem open_rank_meas (hb : Measurable B) (hf : Measurable f) :
    Measurable (fun a => (B a).real (Iio (f a))) := by
  let U := {p : α × ℝ | p.2 < f p.1}
  have hu : MeasurableSet U := measurableSet_lt measurable_snd (hf.comp measurable_fst)
  have h := variable_integral_meas hb
    ((measurable_one : Measurable (1 : α × ℝ → ENNReal)).indicator hu)
  have he (a : α) :
      (∫⁻ y, U.indicator (1 : α × ℝ → ENNReal) (a,y) ∂B a) = B a (Iio (f a)) := by
    change (∫⁻ y, (Iio (f a)).indicator (1 : ℝ → ENNReal) y ∂B a) = _
    rw [lintegral_indicator measurableSet_Iio]
    simp
  simp_rw [he] at h
  exact h.ennreal_toReal

theorem jump_meas (hb : Measurable B) (hf : Measurable f) :
    MeasurableSet {a | jump (B a) (f a)} :=
  measurableSet_lt (open_rank_meas hb hf) (closed_rank_meas hb hf)

theorem witness_meas (hb : Measurable B) (hf : Measurable f) (q : ℚ) :
    MeasurableSet {a | witness (B a) (f a) q} :=
  (measurableSet_lt (open_rank_meas hb hf) measurable_const).inter
    (measurableSet_lt measurable_const (closed_rank_meas hb hf))

theorem mark_meas (hb : Measurable B) (hf : Measurable f) :
    Measurable (fun a => mark (B a) (f a)) :=
  vector_cont.measurable.comp ((closed_rank_meas hb hf).div
    (((Measure.measurable_coe MeasurableSet.univ).comp hb).ennreal_toReal))

end Measurable

end Directions.Rank28
