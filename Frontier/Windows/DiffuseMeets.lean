/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.DiffuseUniform
public import Frontier.Windows.DiffuseGrid

/-!
# Finite exchange classes and genuine local triangles
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

variable (P : Flow Ω)

def together (ω : Ω) : Rich.Relation :=
  fun i j k => ∃ t, P.Swap ω t i j ∧ P.Swap ω t i k

def Clear (ω : Ω) (L : ℕ) (t x u y z : ℤ) : Prop :=
  P.Pattern ω L t x u y z ∧ ¬P.together ω x y z ∧ ¬P.together ω u y z

def BoundedTrack (ω : Ω) (C : ℕ) (i : ℤ) : Prop :=
  ∀ t : ℤ, (P.rank ω t i).natAbs ≤ C*(t.natAbs+1)

def Diagram (ω : Ω) (L C : ℕ) : Prop :=
  ∃ u y z, P.Clear ω L 0 0 u y z ∧ P.Sparse ω y ∧
    ∀ i ∈ ({0,u,y,z} : Finset ℤ), P.BoundedTrack ω C i

theorem together_root (ω : Ω) (t a i j k : ℤ) :
    P.together (P.root ω t a) (P.renumber ω t a i) (P.renumber ω t a j)
      (P.renumber ω t a k) ↔ P.together ω i j k := by
  simp only [together,renumber,P.swap_root]
  constructor
  · exact fun ⟨u,hu⟩ => ⟨t+u,hu⟩
  exact fun ⟨u,hu⟩ => ⟨u-t,by rwa [add_sub_cancel]⟩

variable {P} {ω : Ω} {L C : ℕ} {t a i k l : ℤ}

theorem Separated.clear (h : P.Separated ω) (L : ℕ) (t a x u y z : ℤ) :
    P.Clear (P.root ω t a) L 0 (P.renumber ω t a x) (P.renumber ω t a u)
      (P.renumber ω t a y) (P.renumber ω t a z) ↔ P.Clear ω L t x u y z := by
  rw [Clear,Clear,h.pattern,P.together_root,P.together_root]

theorem Single.finite_together (h : P.Single ω) (hf : ∀ k j, {i | P.Swap ω j i k}.Finite) :
    Rich.FiniteClasses (P.together ω) := by
  intro i k
  by_cases he : ∃ t, P.Swap ω t i k
  · obtain ⟨t,ht⟩ := he
    apply (hf i t).subset
    rintro j ⟨a,ha,hj⟩
    rw [h ha ht] at hj
    exact hj.symm
  exact Set.finite_empty.subset fun j ⟨a,ha,_⟩ => (he ⟨a,ha⟩).elim

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem Stationary.measurable_swap (h : P.Stationary μ) (t i k : ℤ) :
    MeasurableSet {ω | P.Swap ω t i k} := by
  simp only [Swap, Flip, Set.ofPred_or, Set.ofPred_and]
  exact ((measurableSet_lt (h.ranks _ _) (h.ranks _ _)).inter
    (measurableSet_lt (h.ranks _ _) (h.ranks _ _))).union
    ((measurableSet_lt (h.ranks _ _) (h.ranks _ _)).inter
      (measurableSet_lt (h.ranks _ _) (h.ranks _ _)))

theorem Stationary.measurable_diff (h : P.Stationary μ) (i k : ℤ) :
    MeasurableSet {ω | P.speed ω i ≠ P.speed ω k} :=
  (measurableSet_eq_fun (h.measurable_speed i) (h.measurable_speed k)).compl

theorem Stationary.measurable_three (h : P.Stationary μ) : MeasurableSet {ω | P.Three ω} := by
  simp only [Three, Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun k => MeasurableSet.iUnion
    fun l => (h.measurable_diff i k).inter ((h.measurable_diff i l).inter (h.measurable_diff k l))

theorem Stationary.measurable_follows (h : P.Stationary μ) (i k : ℤ) :
    MeasurableSet {ω | P.Follows ω i k} := by
  simp only [Follows, Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.const _).inter
    ((measurableSet_eq_fun (h.measurable_speed i) (h.measurable_speed k)).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => h.measurable_diff i j))

theorem Stationary.measurable_near (h : P.Stationary μ) (L : ℕ) (t i k : ℤ) :
    MeasurableSet {ω | P.Near ω L t i k} := by
  simp only [Near, Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter (h.measurable_swap _ _ _)

theorem Stationary.measurable_together (h : P.Stationary μ) (i k j : ℤ) :
    MeasurableSet {ω | P.together ω i k j} := by
  simp only [together,Set.ofPred_exists,Set.ofPred_and]
  exact .iUnion fun t => (h.measurable_swap t i k).inter (h.measurable_swap t i j)

theorem Stationary.measurable_clear (h : P.Stationary μ) (L : ℕ) (t x u y z : ℤ) :
    MeasurableSet {ω | P.Clear ω L t x u y z} := by
  simp only [Clear,Pattern,Set.ofPred_and]
  refine .inter ?_ ((h.measurable_together x y z).compl.inter
    (h.measurable_together u y z).compl)
  exact (h.measurable_follows x u).inter ((h.measurable_swap t x y).inter
    ((h.measurable_near L t x z).inter ((h.measurable_near L t y z).inter
    ((h.measurable_near L t u z).inter (h.measurable_near L t u y)))))

theorem Stationary.measurable_track (h : P.Stationary μ) (C : ℕ) (i : ℤ) :
    MeasurableSet {ω | P.BoundedTrack ω C i} := by
  simp only [BoundedTrack,Set.ofPred_forall]
  exact .iInter fun t => measurableSet_le
    ((measurable_of_countable Int.natAbs).comp (h.ranks t i)) measurable_const

theorem Stationary.measurable_diagram (h : P.Stationary μ) (L C : ℕ) :
    MeasurableSet {ω | P.Diagram ω L C} := by
  simp only [Diagram,Set.ofPred_exists,Set.ofPred_and,Set.ofPred_forall]
  exact .iUnion fun u => .iUnion fun y => .iUnion fun z =>
    (h.measurable_clear L 0 0 u y z).inter ((h.measurable_sparse y).inter
      (.iInter fun i => .iInter fun _ => h.measurable_track C i))

variable [IsFiniteMeasure μ]

theorem Stationary.tight_together (h : P.Stationary μ) (hi : Integrable P.stepSize μ)
    (hs : ∀ᵐ ω ∂μ, P.Single ω) : ∀ᵐ ω ∂μ, Rich.TightClasses (P.together ω) := by
  refine Rich.tight_classes h.measurable_together (fun a =>
    ⟨_,h.root 0 a,Eventually.of_forall fun ω i j k => ?_⟩) ?_
  · have he := P.together_root ω 0 a (a+i) (a+j) (a+k)
    simpa only [renumber,P.initial,add_sub_cancel_left] using he
  filter_upwards [hs,h.finite_swaps hi] with ω h₁ h₂
  exact Single.finite_together (P:=P) (ω:=ω) h₁ h₂

end Flow

end Directions.BandGap.Lift.Rank.Wild
