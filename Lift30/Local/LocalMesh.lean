module

public import Lift30.Local.LocalDisintegrate
/-!
# Equal-volume measurable cells and their representatives

The line and plane meshes are treated by one argument. The finite
window can grow at any rate that eventually covers each compact set.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {X I : Type*} [MeasurableSpace X] {ν : Measure X}

theorem finite_cells_integral {S : Finset I} {idx : X → I} {g : I → ℝ} {C : ℝ}
    (hs : ∀ i, g i ≠ 0 → i ∈ S)
    (hf : ∀ i, MeasurableSet (idx ⁻¹' {i}) ∧ ν (idx ⁻¹' {i}) ≠ ⊤ ∧
      ν.real (idx ⁻¹' {i}) = 1/C) :
    Integrable (fun x => g (idx x)) ν ∧
    (∫ x, g (idx x) ∂ν) = (∑ i ∈ S, g i)/C := by
  classical
  let f (i : I) := (idx ⁻¹' {i}).indicator (fun _ => g i)
  have he : (fun x => g (idx x)) = fun x => ∑ i ∈ S, f i x := by
    funext x
    by_cases hx : idx x ∈ S
    · rw [Finset.sum_eq_single_of_mem (idx x) hx]
      · rw [show f (idx x) x = _ from indicator_of_mem (show x ∈ idx ⁻¹' {idx x} from rfl) _]
      intro j _ hj
      exact indicator_of_notMem (show x ∉ idx ⁻¹' {j} from fun h => hj h.symm) _
    rw [not_ne_iff.mp (mt (hs _) hx)]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    exact indicator_of_notMem (show x ∉ idx ⁻¹' {i} from fun h => hx (h.symm ▸ hi)) _
  have hi (i : I) : Integrable (f i) ν :=
    (integrable_indicator_iff (hf i).1).mpr (integrableOn_const (hf i).2.1)
  rw [show (∫ x, g (idx x) ∂ν) = ∫ x, ∑ i ∈ S, f i x ∂ν from congrArg (integral ν) he,
    he,integral_finsetSum _ (fun i _ => hi i),Finset.sum_div]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),Finset.sum_congr rfl (fun i _ => ?_)⟩
  unfold f
  rw [integral_indicator_const _ (hf i).1,(hf i).2.2,smul_eq_mul,one_div,div_eq_inv_mul]

variable [MetricSpace X]

structure RankMesh (ν : Measure X) (I : Type*) where
  site : ℕ → I → X
  index : ℕ → X → I
  window : ℕ → Finset I
  denominator : ℕ → ℝ
  fibers : ∀ M, 0 < M → ∀ i, MeasurableSet (index M ⁻¹' {i}) ∧
    ν (index M ⁻¹' {i}) ≠ ⊤ ∧ ν.real (index M ⁻¹' {i}) = 1/denominator M
  near : ∀ M, 0 < M → ∀ x, dist (site M (index M x)) x ≤ 1/(M:ℝ)
  exhaustive : ∀ K : Set X, IsCompact K → ∀ᶠ M in atTop, ∀ i, site M i ∈ K → i ∈ window M

variable {Z : Type*} [MetricSpace Z] {ψ : X × Z → ℝ}

def RankMesh.meshSum (m : RankMesh ν I) (M : ℕ) (z : I → Z) (ψ : X × Z → ℝ) : ℝ :=
  (∑ i ∈ m.window M, ψ (m.site M i,z i))/m.denominator M

theorem RankMesh.meshSum_integral (m : RankMesh ν I) (hk : HasCompactSupport ψ) :
    ∀ᶠ M in atTop, ∀ z : I → Z,
      Integrable (fun x => ψ (m.site M (m.index M x),z (m.index M x))) ν ∧
      (∫ x, ψ (m.site M (m.index M x),z (m.index M x)) ∂ν) = m.meshSum M z ψ := by
  have hs : IsCompact (tsupport ψ) := hk
  filter_upwards [eventually_gt_atTop 0,m.exhaustive _ (hs.image continuous_fst)] with M hM he
  intro z
  exact finite_cells_integral (g := fun i => ψ (m.site M i,z i))
    (fun i hi => he i (mem_image_of_mem Prod.fst (subset_tsupport ψ hi))) (m.fibers M hM)

omit [MetricSpace Z] in
theorem RankMesh.measurable_step [MeasurableSpace Z] [Countable I]
    (m : RankMesh ν I) {M : ℕ} (hm : 0 < M) (z : I → Z) :
    Measurable (fun x => z (m.index M x)) := by
  let : MeasurableSpace I := ⊤
  have : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  have h : Measurable (m.index M) := measurable_to_countable' (fun i => (m.fibers M hm i).1)
  exact (measurable_of_countable z).comp h

end Directions.BandGap.Lift
