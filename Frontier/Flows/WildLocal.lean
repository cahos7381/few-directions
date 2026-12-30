/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildSpatial
public import Frontier.Flows.WildSheet

/-!
# Only finitely many opponents of one particle can cross at a fixed label
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
def Local (d : Matrix) (v : ℤ → ℝ) : Prop :=
  ∀ k j, {i | v i ≠ v k ∧ d.hit i k = j}.Finite

namespace Flow
variable {Ω : Type*} {P : Flow Ω} {ω : Ω}

theorem finite_first (h : ∀ᶠ i : ℤ in cofinite, |P.rank ω 1 i - i| * 2 ≤ |i|) (k : ℤ) :
    {i | P.Swap ω 0 i k}.Finite := by
  let M := 2 * |P.rank ω 1 k| + |k| + 1
  refine ((Set.finite_Icc (-M) M).union (eventually_cofinite.mp h)).subset ?_
  intro i hi
  change P.Swap ω 0 i k at hi
  simp only [Swap,Flip,P.initial,zero_add] at hi
  simp only [Set.mem_union,Set.mem_Icc,Set.mem_ofPred_eq,M,abs_eq_max_neg]
  omega

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem Stationary.finite_swaps (ht : P.Stationary μ) (hi : Integrable P.stepSize μ) :
    ∀ᵐ ω ∂μ, ∀ k j, {i | P.Swap ω j i k}.Finite := by
  filter_upwards [ae_all_iff.mpr fun j =>
    (ht.root j 0).quasiMeasurePreserving.ae (ht.remote hi)] with ω h k j
  have hh := (finite_first (h j) (P.rank ω j k)).preimage
    (f := P.rank ω j) (P.bij ω j).1.injOn
  apply hh.subset
  intro i he
  have ha := P.swap_root ω j 0 0 i k
  rw [sub_zero,sub_zero,add_zero] at ha
  exact ha.mpr he

theorem Stationary.local_hits (ht : P.Stationary μ) (hi : Integrable P.stepSize μ) :
    ∀ᵐ ω ∂μ, Local (P.grid ω) (P.speed ω) := by
  filter_upwards [ht.finite_swaps hi,ht.drifts hi] with ω hf hd k j
  refine (hf k j).subset ?_
  rintro i ⟨hi,rfl⟩
  exact Travelling.contacts hd hi

end Flow

end Directions.BandGap.Lift.Rank.Wild
