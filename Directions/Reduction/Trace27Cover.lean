module

public import Directions.Reduction.Trace27Basis

/-!
# From rectangular observations to lower bounds on open sets
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace α] [TopologicalSpace β]
variable {B : MaskBasis α} {D : MaskBasis β} {P : ι → Measure α} {Q : ι → Measure β}
    {μ : Measure α} {ν : Measure β} {l : Filter ι}

def MaskLimit (B : MaskBasis α) (P : ι → Measure α) (l : Filter ι) (μ : Measure α) :=
  ∀ X ∈ B.sets, Tendsto (fun i => (P i).real X) l (𝓝 (μ.real X))

theorem MaskLimit.prod [∀ i, IsFiniteMeasure (P i)] [∀ i, IsFiniteMeasure (Q i)]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hp : MaskLimit B P l μ) (hq : MaskLimit D Q l ν) :
    MaskLimit (B.prod D) (fun i => (P i).prod (Q i)) l (μ.prod ν) := by
  rintro _ ⟨X,hx,Y,hy,rfl⟩
  change Tendsto (fun i => ((P i).prod (Q i)).real (X ×ˢ Y)) l (𝓝 ((μ.prod ν).real (X ×ˢ Y)))
  simpa only [measureReal_prod_prod] using (hp _ hx).mul (hq _ hy)

theorem MaskLimit.finite_union [∀ i, IsFiniteMeasure (P i)] [IsFiniteMeasure μ]
    (hp : MaskLimit B P l μ) {J : Type*} (F : Finset J)
    (A : J → Set α) (ha : ∀ j, A j ∈ B.sets) :
    Tendsto (fun i => (P i).real (⋃ j ∈ F,A j)) l (𝓝 (μ.real (⋃ j ∈ F,A j))) := by
  classical
  induction F using Finset.induction_on generalizing A with
  | empty => simp; exact tendsto_const_nhds
  | @insert j F _ ih =>
    let C := fun k => A j ∩ A k
    have hc : ∀ k, C k ∈ B.sets := fun k => B.meet _ (ha j) _ (ha k)
    have h₁ := ih A ha
    have h₂ := ih C hc
    have he (η : Measure α) [IsFiniteMeasure η] :
        η.real (⋃ k ∈ insert j F,A k) =
          η.real (A j) + η.real (⋃ k ∈ F,A k) - η.real (⋃ k ∈ F,C k) := by
      rw [Finset.set_biUnion_insert,eq_sub_iff_add_eq]
      have hm : MeasurableSet (⋃ k ∈ F,A k) := MeasurableSet.biUnion (Finset.countable_toSet F)
        (fun k _ => B.meas _ (ha k))
      have hv := measureReal_union_add_inter (μ := η) (s := A j) hm
        (measure_lt_top η _).ne (measure_lt_top η _).ne
      simp only [inter_iUnion] at hv
      exact hv
    simp_rw [he]
    exact ((hp _ (ha j)).add h₁).sub h₂

theorem MaskBasis.open_subfamily (B : MaskBasis α) {U : Set α} (hu : IsOpen U) :
    ∃ J : Set (Set α), J.Countable ∧ J ⊆ B.sets ∧ U = ⋃ X : J, X.val := by
  let J := {X ∈ B.sets | X ⊆ U}
  have hj : J ⊆ B.sets := fun _ h => h.1
  refine ⟨J,B.small.mono hj,hj,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨A,ha,hm,hi⟩ := B.cover x U (hu.mem_nhds hx)
    exact mem_iUnion.mpr ⟨⟨A,ha,hi⟩,hm⟩
  · intro h
    obtain ⟨X,hx⟩ := mem_iUnion.mp h
    exact X.property.2 hx

omit [TopologicalSpace α] in
theorem mask_open_approx [IsFiniteMeasure μ] {J : Type*} [Countable J]
    (A : J → Set α) {c : ℝ} (hc : c < μ.real (⋃ j,A j)) :
    ∃ F : Finset J, c < μ.real (⋃ j ∈ F,A j) := by
  let u := fun F : Finset J => ⋃ j ∈ F,A j
  have hm : Monotone u := by
    intro F G h x hx
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨j,h hj,hx⟩
  have he : (⋃ F,u F) = ⋃ j,A j := (iUnion_eq_iUnion_finset A).symm
  have ht := (ENNReal.tendsto_toReal (measure_lt_top μ _).ne).comp
    (tendsto_measure_iUnion_atTop (μ := μ) hm)
  rw [he] at ht
  exact (ht.eventually (eventually_gt_nhds hc)).exists

theorem MaskLimit.lower [∀ i, IsFiniteMeasure (P i)] [IsFiniteMeasure μ]
    (hp : MaskLimit B P l μ) {U : Set α} (hu : IsOpen U) {c : ℝ} (hc : c < μ.real U) :
    ∀ᶠ i in l, c < (P i).real U := by
  obtain ⟨J,hj,hb,he⟩ := B.open_subfamily hu
  have := hj.to_subtype
  rw [he] at hc ⊢
  obtain ⟨F,hf⟩ := mask_open_approx (μ := μ) (fun j : J => j.val) hc
  have ht := hp.finite_union F (fun j : J => j.val) (fun j => hb j.property)
  filter_upwards [ht.eventually (eventually_gt_nhds hf)] with i hi
  exact hi.trans_le (measureReal_mono (iUnion₂_subset fun j _ => subset_iUnion _ j))

end Trace
end Directions
