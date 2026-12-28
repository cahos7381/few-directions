module

public import Directions.Reduction.Trace27Trim

/-!
# The trimmed identity implies all three families of ordinary mixed moments
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace Chord

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {Λ γ : Measure ℝ} {s b R t : ℝ}
    {U : Set (ℝ × ℝ)} {X Y : Set ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → Measure ℝ}
    {r : ℕ → ℝ} {A : ℕ → Set ℝ}

theorem rectangle_boundary [IsFiniteMeasure γ]
    (hx : γ (frontier X) = 0) (hy : γ (frontier Y) = 0) :
    (γ.prod γ) (frontier (X ×ˢ Y)) = 0 := by
  rw [frontier_prod_eq]
  apply measure_union_null
  · rw [Measure.prod_prod,hy,mul_zero]
  · rw [Measure.prod_prod,hx,zero_mul]

theorem cut_test [IsFiniteMeasure γ] [NullSingletonClass γ] (p : CutPair) :
    Test γ (Iic (lo p) ×ˢ Ioi (hi p)) := by
  refine ⟨measurableSet_Iic.prod measurableSet_Ioi,
    ⟨hi p-lo p,sub_pos.mpr (cut_gap p),?_⟩,?_⟩
  · intro x hx
    exact (sub_le_sub (le_of_lt hx.2) hx.1).trans (le_abs_self _)
  · exact rectangle_boundary (by rw [frontier_Iic,measure_singleton])
      (by rw [frontier_Ioi,measure_singleton])

theorem square_test [IsFiniteMeasure γ] [NullSingletonClass γ] (hx : MeasurableSet X)
    (hb : γ (frontier X) = 0) (ht : 0 < t) :
    Test γ ((X ×ˢ X) \ closePairs t) := by
  refine ⟨(hx.prod hx).diff (closePairs_measurable _),⟨t,ht,?_⟩,?_⟩
  · intro x h
    exact (not_lt.mp (show ¬ |x.1-x.2| < t from h.2)).trans_eq (abs_sub_comm _ _)
  · change (γ.prod γ) (frontier ((X ×ˢ X) ∩ (closePairs t)ᶜ)) = 0
    apply null_inter (rectangle_boundary hb hb)
    rw [frontier_compl]
    have hi : frontier (closePairs t) ⊆ {x : ℝ × ℝ | |x.1-x.2| = t} := by
      unfold closePairs
      apply frontier_lt_subset_eq <;> fun_prop
    refine measure_mono_null (hi.trans ?_) (product_len_null t)
    intro x h
    exact (abs_sub_comm x.2 x.1).trans h

def squareRead (U : Set (ℝ × ℝ)) (μ : Measure ℝ) := (μ.prod μ).real U

/-- This is the local form of the ordinary edge disintegration identity.
It makes no reference to an unknown central law. -/
def Sampled (P : Measure Ω) (Z : ℕ → Ω → Measure ℝ)
    (ρ : Measure (ℝ × ℝ)) (s b : ℝ) (r : ℕ → ℝ) (A : ℕ → Set ℝ) : Prop :=
  ∀ U : Set (ℝ × ℝ), MeasurableSet U → (∃ d : ℝ, 0 < d ∧ Gap d U) →
    ∀ j, Integrable (fun ω => squareRead U (Z j ω)) P ∧
      (∫ ω,squareRead U (Z j ω) ∂P) = trimmed ρ s b U (r j) (A j)

theorem Sampled.mean [IsFiniteMeasure ρ] [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hz : Sampled P Z ρ s b r A) (hs : OrdinarySlice ρ s b γ)
    (hp : HorizontalBound ρ R) (ho : ObservationBound ρ Λ)
    (ha : Negligible Λ r A) (hu : Test γ U) :
    MeanLimit P Z γ (squareRead U) := by
  have ht := hz U hu.meas hu.separate
  refine ⟨fun j => (ht j).1,?_⟩
  simp_rw [(ht _).2]
  exact trimmed_limit hs hp ho ha hu

theorem Sampled.cut_averages [IsFiniteMeasure ρ] [IsFiniteMeasure γ] [NullSingletonClass γ]
    [∀ j ω, IsFiniteMeasure (Z j ω)] (hz : Sampled P Z ρ s b r A)
    (hs : OrdinarySlice ρ s b γ) (hp : HorizontalBound ρ R) (ho : ObservationBound ρ Λ)
    (ha : Negligible Λ r A) : CutAverages P Z γ := by
  constructor
  · intro p
    have ht := hz.mean hs hp ho ha (cut_test p)
    simp only [MeanLimit,squareRead,measureReal_prod_prod] at ht
    exact ht
  · intro p t ht
    exact hz.mean hs hp ho ha (square_test measurableSet_Iic
      (by rw [frontier_Iic,measure_singleton]) ht)
  · intro p t ht
    exact hz.mean hs hp ho ha (square_test measurableSet_Ioi
      (by rw [frontier_Ioi,measure_singleton]) ht)

theorem sampled_contradiction [IsProbabilityMeasure P] [∀ j ω, IsFiniteMeasure (Z j ω)]
    [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {C M l k : ℝ} {S : Set (Measure ℝ)}
    (hs : TestedBox S R C) (hw : PlaneScreen ρ Λ) (ho : OrdinaryFamily ρ Λ M S)
    (ha : Sampled P Z ρ s 0 r A) (hr : OrdinaryRows P Z S l)
    (he : Negligible Λ r A) (hv : ObservationBound ρ Λ) (hl : DensityAt Λ s l)
    (h₀ : NoCenterLines ρ) (ht : RayData ρ s k ν) (hz : ν {0} = 0) (hk : 0 < k)
    (hp : HorizontalBound ρ R) (hm : ScaledMinimum ρ s) (hd : l ≤ 3 / 2 * k) :
    False := by
  obtain ⟨hf,hn,_,hc,hm',hr',_⟩ := central_trace hw hv hl h₀ ht hz hk hp hm
  exact plane_contradiction hs hw ho (ha.cut_averages hc hp hv he) hr
    (by rwa [hr']) hm' (by rwa [hr'])

end Chord

end Trace
end Directions
