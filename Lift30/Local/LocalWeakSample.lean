module

public import Lift30.Local.LocalMeshes
/-!
# Joint extraction of the two unmarked limits

The clock and initial-pair marks may both depend on the scale. The
limiting kernels are probability measures at every base point.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z]
    {ι κ : Type*} {l : Filter ι} {l' : Filter κ} {s : κ → ι}

theorem AxisLimit.comp {N : ι → ℕ} {S : ι → ℤ → Z} {L : ℝ → Measure Z}
    (h : AxisLimit l N S L) (hs : Tendsto s l' l) :
    AxisLimit l' (N ∘ s) (S ∘ s) L :=
  fun ψ hc hk hp => (h ψ hc hk hp).comp hs

theorem GridLimit.comp {N : ι → ℕ} {Y : ι → ℤ → ℤ → Z} {M : ℝ × ℝ → Measure Z}
    (h : GridLimit l N Y M) (hs : Tendsto s l' l) :
    GridLimit l' (N ∘ s) (Y ∘ s) M :=
  fun ψ hc hk hp => (h ψ hc hk hp).comp hs

variable [CompactSpace Z] [BorelSpace Z] [Nonempty Z] {N : ℕ → ℕ}

theorem AxisLimit.subsequence (ht : Tendsto N atTop atTop) (hn : ∀ n, 0 < N n)
    (S : ℕ → ℤ → Z) :
    ∃ (s : ℕ → ℕ) (L : ℝ → Measure Z), StrictMono s ∧ EvalMeasurable L ∧
      (∀ t, L t univ = 1) ∧ AxisLimit atTop (N ∘ s) (S ∘ s) L :=
  lineMesh.subsequence lineDensity ht hn S

theorem GridLimit.subsequence (ht : Tendsto N atTop atTop) (hn : ∀ n, 0 < N n)
    (Y : ℕ → ℤ → ℤ → Z) :
    ∃ (s : ℕ → ℕ) (M : ℝ × ℝ → Measure Z), StrictMono s ∧ EvalMeasurable M ∧
      (∀ p, M p univ = 1) ∧ GridLimit atTop (N ∘ s) (Y ∘ s) M := by
  have : IsFiniteMeasureOnCompacts rankPlane := by unfold rankPlane; infer_instance
  exact planeMesh.subsequence planeDensity ht hn (fun n p => Y n p.1 p.2)

theorem common_weak_subsequence (ht : Tendsto N atTop atTop) (hn : ∀ n, 0 < N n)
    (S : ℕ → ℤ → Z) (Y : ℕ → ℤ → ℤ → Z) :
    ∃ (s : ℕ → ℕ) (L : ℝ → Measure Z) (M : ℝ × ℝ → Measure Z), StrictMono s ∧
      EvalMeasurable L ∧ (∀ t, L t univ = 1) ∧
      EvalMeasurable M ∧ (∀ p, M p univ = 1) ∧
      AxisLimit atTop (N ∘ s) (S ∘ s) L ∧ GridLimit atTop (N ∘ s) (Y ∘ s) M := by
  obtain ⟨s,L,hs,hL,hl,he⟩ := AxisLimit.subsequence ht hn S
  obtain ⟨t,M,ht',hM,hm,he'⟩ := GridLimit.subsequence
    (ht.comp hs.tendsto_atTop) (fun n => hn (s n)) (Y ∘ s)
  exact ⟨s ∘ t,L,M,hs.comp ht',hL,hl,hM,hm,he.comp ht'.tendsto_atTop,he'⟩

end Directions.BandGap.Lift
