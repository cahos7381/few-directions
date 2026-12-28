module

public import Directions.Reduction.Trace27Choose

/-!
# A deterministic subsequence of ordinary slices sufficient for the central contradiction
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {S : Set (Measure ℝ)} {γ μ : Measure ℝ} {R C L : ℝ} {w : CutPair}
variable {μs : ℕ → Measure ℝ} {Ls : ℕ → ℝ}

structure Selection (S : Set (Measure ℝ)) (L : ℝ) (γ : Measure ℝ) (w : CutPair)
    (μs : ℕ → Measure ℝ) (Ls : ℕ → ℝ) : Prop where
  marked_all : ∀ j, μs j ∈ marked S w (pairMass w γ / 2)
  rational : ∀ j, RationalTests (Ls j) (μs j)
  labels : Tendsto Ls atTop (𝓝 L)
  anchor_bound : ∀ j : ℕ, pairMass w γ - 1 / (j + 1 : ℝ) ≤ pairMass w (μs j)
  errors : ∀ p, Tendsto (fun j => imbalance γ p (μs j) ^ 2) atTop (𝓝 0)

theorem select_sequence [IsFiniteMeasure γ]
    (hs : TestedBox S R C) (hw : WindowScreen S)
    (ha : Approximates S L γ w) (hp : 0 < pairMass w γ) :
    ∃ μs Ls, Selection S L γ w μs Ls := by
  have : Nonempty CutPair := ⟨w⟩
  obtain ⟨q, hq⟩ := exists_surjective_nat CutPair
  let F := fun j : ℕ => (Finset.range j).image q
  let ε := fun j : ℕ => min (1 / (j + 1 : ℝ)) (pairMass w γ / 2)
  have he (j : ℕ) : 0 < ε j := lt_min (by positivity) (half_pos hp)
  have he' (j : ℕ) : ε j ≤ 1 / (j + 1 : ℝ) := min_le_left _ _
  choose μs hm Ls hl hr hg hi using fun j => select_finite hs hw ha hp (F j) (he j) (min_le_right _ _)
  refine ⟨μs, Ls, hm, hr, ?_, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro δ hd
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (eventually_lt_nhds hd)
    filter_upwards [ht] with j hj
    rw [Real.dist_eq]
    exact ((hl j).trans (he' j)).trans_lt hj
  · intro j
    exact (sub_le_sub_left (he' j) _).trans (hg j)
  · intro p
    obtain ⟨i, rfl⟩ := hq p
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · exact Eventually.of_forall fun _ => sq_nonneg _
    filter_upwards [eventually_gt_atTop i] with j hj
    exact (hi j _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hj, rfl⟩)).trans (he' j)

theorem Selection.large_limit [IsFiniteMeasure γ] [NullSingletonClass γ]
    [IsFiniteMeasure μ] [NullSingletonClass μ] [∀ j, IsFiniteMeasure (μs j)]
    (h : Selection S L γ w μs Ls)
    (hm : 0 < mass γ) (hp : 0 < pairMass w γ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hF : WeakCDF (μs ∘ φ) μ)
    (hB : InBox μ R) (hb : ∀ j, InBox (μs (φ j)) R) :
    ∃ a : NNReal, 1 ≤ (a : ℝ) ∧ μ = a • γ := by
  have : ∀ j, IsFiniteMeasure ((μs ∘ φ) j) :=
    fun j => inferInstanceAs (IsFiniteMeasure (μs (φ j)))
  apply scalar_large hm _ hp
  · have h₁ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (pairMass w γ)
    rw [sub_zero] at h₁
    exact le_of_tendsto_of_tendsto (h₁.comp hφ.tendsto_atTop)
      (pair_tendsto hF hB hb w) (Eventually.of_forall fun j => h.anchor_bound _)
  intro p
  have he := tendsto_nhds_unique ((imbalance_tendsto hF hB hb γ p).pow 2)
    ((h.errors p).comp hφ.tendsto_atTop)
  exact sq_eq_zero_iff.mp he

theorem selected_multiple [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hs : TestedBox S R C) (hw : WindowScreen S)
    (ha : Approximates S L γ w) (hp : 0 < pairMass w γ) (hm : 0 < mass γ) :
    ∃ a : NNReal, 1 ≤ (a : ℝ) ∧ IntervalTests L (a • γ) := by
  obtain ⟨μs, Ls, h⟩ := select_sequence hs hw ha hp
  have hi : ∀ j, IsFiniteMeasure (μs j) := fun j => (hs _ (h.marked_all j).1).1
  have hb : ∀ j, InBox (μs j) R := fun j => (hs _ (h.marked_all j).1).2.1
  have hmass : BddAbove (range (fun j => mass (μs j))) := by
    refine ⟨pairBound C w, ?_⟩
    rintro m ⟨j, rfl⟩
    exact hs.mass_le (h.marked_all j).1 ((half_pos hp).trans_le (h.marked_all j).2)
  obtain ⟨φ, μ, hφ, hμ, hnull, hB, hF⟩ :=
    (marked_diffuse hs hw w (half_pos hp)).subseq h.marked_all hb hmass
  have hb' (j : ℕ) : InBox (μs (φ j)) (R+1) := (hb _).enlarge (by linarith)
  obtain ⟨a, ha, he⟩ := h.large_limit hm hp hφ hF hB hb'
  have : ∀ j, IsFiniteMeasure ((μs ∘ φ) j) := fun j => hi _
  refine ⟨a, ha, ?_⟩
  rw [← he]
  exact interval_tests_limit hF hB hb' (h.labels.comp hφ.tendsto_atTop)
    (fun j => h.rational _)

theorem selection_contradiction [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hs : TestedBox S R C) (hw : WindowScreen S)
    (ha : ∀ w, 0 < pairMass w γ → Approximates S L γ w)
    (hd : 0 < radius γ) (hm : MinAtZero γ) (hl : L ≤ 3 / 2 * radius γ) :
    False := by
  have hmass := mass_pos_of_radius hd
  obtain ⟨w, hp⟩ := pair_anchor hmass (median_balance (measure_singleton _) hm)
  obtain ⟨a, ha, ht⟩ := selected_multiple hs hw (ha w hp) hp hmass
  exact no_multiple_tests hd hm hl ha ht

end Trace
end Directions
