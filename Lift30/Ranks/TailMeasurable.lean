/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.TailMotion

/-!
# Stationarity of the arithmetic test without measurable frames
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Tail

open Directions.LatticeGap MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → Grid ℤ}
  {v u : Ω → ℤ → ℝ} {K : Type*} [Field K] [NumberField K]

structure Process (μ : Measure Ω) (g : Ω → Grid ℤ) (v u : Ω → ℤ → ℝ) : Prop where
  rank : ∀ j i, Measurable (fun ω => (g ω).rank j i)
  speed : ∀ i, Measurable (fun ω => v ω i)
  position : ∀ i, Measurable (fun ω => u ω i)
  move : ∀ p, ∃ f : Ω → Ω, MeasurePreserving f μ μ ∧
    ∀ᵐ ω ∂μ, ∃ e s b, Motion (g ω) (g (f ω)) (v ω) (u ω) (v (f ω)) (u (f ω)) p e s b

theorem all_set {I : Type*} [Countable I] {f : I → Ω → Prop}
    (h : ∀ i, MeasurableSet {ω | f i ω}) : MeasurableSet {ω | ∀ i, f i ω} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

theorem some_set {I : Type*} [Countable I] {f : I → Ω → Prop}
    (h : ∀ i, MeasurableSet {ω | f i ω}) : MeasurableSet {ω | ∃ i, f i ω} := by
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion h

theorem both_set {a b : Ω → Prop} (ha : MeasurableSet {ω | a ω}) (hb : MeasurableSet {ω | b ω}) :
    MeasurableSet {ω | a ω ∧ b ω} := ha.inter hb

theorem Process.read_set (h : Process μ g v u) (σ : K →ₐ[ℚ] ℝ) (k N : ℕ) (w : Window) :
    MeasurableSet {ω | readable σ (g ω) (v ω) (u ω) k N w} := by
  let : Countable K := Countable.of_equiv _ (Module.finBasis ℚ K).equivFun.symm.toEquiv
  have hin (i : ℤ) : MeasurableSet {ω | inside (g ω) k w i} :=
    (h.rank w.1 i) (Set.to_countable _).measurableSet
  unfold readable
  refine all_set fun i => all_set fun j => all_set fun l => ?_
  apply (hin i).imp
  apply (hin j).imp
  apply (hin l).imp
  have hd : Measurable (fun ω => det (v ω i,u ω i) (v ω j,u ω j) (v ω l,u ω l)) :=
    (((h.speed j).sub (h.speed i)).mul ((h.position l).sub (h.position i))).sub
      (((h.position j).sub (h.position i)).mul ((h.speed l).sub (h.speed i)))
  apply (measurableSet_eq_fun hd (measurable_const (a:=(0:ℝ)))).compl.imp
  refine all_set fun r => (hin r).imp (some_set fun a => some_set fun b => ?_)
  refine both_set (MeasurableSet.const _) (both_set (MeasurableSet.const _) ?_)
  unfold spans affine
  refine both_set (measurableSet_eq_fun (h.speed r) ?_)
    (measurableSet_eq_fun (h.position r) ?_)
  · exact ((h.speed i).add (measurable_const.mul ((h.speed j).sub (h.speed i)))).add
      (measurable_const.mul ((h.speed l).sub (h.speed i)))
  exact ((h.position i).add (measurable_const.mul ((h.position j).sub (h.position i)))).add
    (measurable_const.mul ((h.position l).sub (h.position i)))

def reject (σ : K →ₐ[ℚ] ℝ) (g : Ω → Grid ℤ) (v u : Ω → ℤ → ℝ)
    (k N : ℕ) (w : Window) : Set Ω :=
  {ω | ¬readable σ (g ω) (v ω) (u ω) k N w}

theorem Process.stationary (h : Process μ g v u) (σ : K →ₐ[ℚ] ℝ) (k N : ℕ) :
    Stationary μ (reject σ g v u k N) := by
  refine ⟨fun w => (h.read_set σ k N w).compl,fun p => ?_⟩
  obtain ⟨f,hf,hm⟩ := h.move p
  refine ⟨f,hf,?_⟩
  filter_upwards [hm] with ω hw w
  obtain ⟨e,s,b,he⟩ := hw
  exact not_congr (he.read_iff ..)

end Directions.BandGap.Lift.Tail
