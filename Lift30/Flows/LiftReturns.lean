/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LiftOpenness
public import Lift30.Flows.LiftExclusion
public import Lift30.Flows.LabelFrequent

/-!
# Neighborhoods of actual marks occur at positive density
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Incidence

open MeasureTheory Topology Function Rank
open Directions.LatticeGap


open TopologicalSpace
open _root_.Lift30.Second (frequent Frequent visits interval)

def members (p : ℤ → Point) (U : Set Point) (n : ℕ) :=
  (Tail.axis n).filter fun i => p i ∈ U

def Returns (p : ℤ → Point) : Prop :=
  ∀ i : ℤ, ∀ U ∈ 𝓝 (p i), ∃ k : ℕ, 0 < k ∧
    ∀ᶠ n in atTop, n ≤ k*(members p U n).card

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : Ω → ℤ → Point}

theorem returns [IsFiniteMeasure μ] (hm : ∀ i, Measurable (fun x => p x i))
    (ht : ∀ k : ℤ, ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
      ∀ᵐ x ∂μ, ∀ i, p (T x) i = p x (k+i)) :
    ∀ᵐ x ∂μ, Returns (p x) := by
  let E := fun (U : Set Point) i => {x | p x i ∈ U}
  have h (A : Set Point) (hA : A ∈ countableBasis Point) :
      ∀ᵐ x ∂μ, Frequent (E A) x := by
    refine frequent (μ := μ) ⟨fun i => hm i (isOpen_of_mem_countableBasis hA).measurableSet,?_⟩
    intro k
    obtain ⟨T,hT,he⟩ := ht k
    refine ⟨T,hT,?_⟩
    filter_upwards [he] with x hx i
    change p x (k+i) ∈ A ↔ p (T x) i ∈ A
    rw [hx]
  filter_upwards [(ae_ball_iff (countable_countableBasis Point)).mpr h] with x hx i U hU
  obtain ⟨A,hA,ha,hsub⟩ := (isBasis_countableBasis Point).mem_nhds_iff.mp hU
  obtain ⟨k,hk,he⟩ := hx A hA ⟨i,ha⟩
  refine ⟨k,hk,?_⟩
  filter_upwards [he] with n hn
  have hz : (0:ℤ) ∈ Tail.axis (n/2) := by rw [Tail.axis,mem_Icc];omega
  refine (hn _ hz).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro j hj
  obtain ⟨hj,hm⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨?_,hsub hm⟩
  simp only [Tail.axis,interval,mem_Icc] at hj ⊢
  omega

theorem many {w : ℤ → Point} (hr : Returns w) {i : ℤ} {U : Set Point} (hU : U ∈ 𝓝 (w i)) :
    ∃ K : ℕ, ∀ A : ℕ, 0 < A → K ≤ A →
      ∀ᶠ m in atTop, Cluster (A*m) m (members w U (A*m)) := by
  obtain ⟨k,hk,he⟩ := hr i U hU
  refine ⟨k*6,fun A ha hA => ?_⟩
  filter_upwards [(grows ha).eventually he] with m hm
  refine ⟨?_,filter_subset ..⟩
  apply Nat.le_of_mul_le_mul_left _ hk
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ hA).trans hm

end Directions.BandGap.Lift.Incidence
