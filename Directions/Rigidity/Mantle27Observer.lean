module

public import Directions.Rigidity.Mantle27RatRadius

/-!
# Direction measures as seen from a marked observer
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


variable {μ : Measure ℂ} [IsFiniteMeasure μ] {S T : Set ℂ} {p q : ℂ}
  {s h L : ℝ} {σ : Measure ℝ} [IsFiniteMeasure σ] {F : ℝ → ℝ}

def rawDirection (p q : ℂ) := (p.im-q.im)/(p.re-q.re)

theorem rawDirection_measurable (p : ℂ) : Measurable (rawDirection p) := by
  unfold rawDirection
  fun_prop

def sightline (S : Set ℂ) (p : ℂ) := S ∩ {q : ℂ | p.re ≠ q.re}

theorem sightline_measurable (hS : MeasurableSet S) (p : ℂ) : MeasurableSet (sightline S p) :=
  hS.inter (measurableSet_eq_fun measurable_const Complex.continuous_re.measurable).compl

def seen (μ : Measure ℂ) (S : Set ℂ) (p : ℂ) : Measure ℝ :=
  (μ.restrict (sightline S p)).map (rawDirection p)

instance (p : ℂ) : IsFiniteMeasure (seen μ S p) := by unfold seen; infer_instance

omit [IsFiniteMeasure μ] in
theorem seen_mono (h : S ⊆ T) (μ : Measure ℂ) (p : ℂ) :
    seen μ S p ≤ seen μ T p :=
  Measure.map_mono (Measure.restrict_mono_set _ (inter_subset_inter_left _ h))
    (rawDirection_measurable _)

theorem measurable_boxMean_seen (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hS : MeasurableSet S) (h : ℝ) :
    Measurable (fun a : ℂ × ℝ => boxMean (seen μ S a.1) a.2 h) := by
  have hm : MeasurableSet {a : (ℂ × ℝ) × ℂ |
      rawDirection a.1.1 a.2 ∈ Metric.closedBall a.1.2 h ∧
        a.2 ∈ S ∧ a.1.1.re ≠ a.2.re} := by
    simp only [Metric.mem_closedBall,rawDirection]
    have hd : Measurable (fun a : (ℂ × ℝ) × ℂ => dist
        ((a.1.1.im-a.2.im)/(a.1.1.re-a.2.re)) a.1.2) := by fun_prop
    have he : MeasurableSet {a : (ℂ × ℝ) × ℂ | a.1.1.re = a.2.re} := by
      apply measurableSet_eq_fun <;> fun_prop
    exact (measurableSet_le hd measurable_const).inter ((measurable_snd hS).inter he.compl)
  simp only [boxMean,measureReal_def,seen,Measure.map_apply (rawDirection_measurable _)
    measurableSet_closedBall,Measure.restrict_apply
      ((rawDirection_measurable _) measurableSet_closedBall)]
  exact (measurable_measure_prodMk_left (ν := μ) hm).ennreal_toReal.div measurable_const

theorem ae_seen_differentiates (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hS : MeasurableSet S) :
    ∀ᵐ s : ℝ, ∀ᵐ p ∂μ, ∃ L, BoxData (seen μ S p) s L := by
  have hm := measurableSet_boxData (fun a : ℂ × ℝ => seen μ S a.1)
    Prod.snd (fun r => measurable_boxMean_seen μ hS r)
  apply (Measure.ae_ae_comm (p := fun p s => ∃ L, BoxData (seen μ S p) s L) hm).mp
  exact ae_of_all _ (fun p => (boxData_ae _).mono fun _ hs => ⟨_,hs⟩)

end Directions.Mantle
