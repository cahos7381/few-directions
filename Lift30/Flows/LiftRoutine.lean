/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LiftRadius

/-!
# Most labels pass each fixed local test in a stationary process
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Incidence

open MeasureTheory Topology Function Rank
open Directions.LatticeGap


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {τ c : Ω → ℤ → ℝ}

structure ClockLaw (μ : Measure Ω) (τ c : Ω → ℤ → ℝ) : Prop where
  times : ∀ j, Measurable (fun x => τ x j)
  marks : ∀ j, Measurable (fun x => c x j)
  growth : ∀ᵐ x ∂μ, UnitGrowth (τ x)
  move : ∀ k : ℤ, ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
    ∀ᵐ x ∂μ, ∀ j, τ (T x) j = τ x (k+j)-τ x k ∧ c (T x) j = c x (k+j)

namespace ClockLaw

theorem measurable (h : ClockLaw μ τ c) (r D : ℕ) (i : ℤ) :
    MeasurableSet {x | remote (τ x) (c x) r D i} := by
  simp only [remote,linked,Set.ofPred_exists,Set.ofPred_and,Set.ofPred_or]
  refine .iUnion fun j => (MeasurableSet.const _).inter
    ((measurableSet_eq_fun (h.times _) (h.times _)).union (.iUnion fun b =>
      (MeasurableSet.const _).inter ?_))
  exact (measurableSet_eq_fun (h.marks _) (h.marks _)).compl.inter
    ((measurableSet_le (continuous_abs.measurable.comp (h.marks _)) measurable_const).inter (measurableSet_eq_fun
      (((h.times _).sub (h.times _)).mul ((h.marks _).sub (h.marks _)))
      (((h.times _).sub (h.times _)).mul ((h.marks _).sub (h.marks _)))))

theorem stationary (h : ClockLaw μ τ c) (r D : ℕ) :
    Rank.Stationary μ (fun i => {x | remote (τ x) (c x) r D i}) := by
  refine ⟨h.measurable r D,fun k => ?_⟩
  obtain ⟨T,hT,he⟩ := h.move k
  refine ⟨T,hT,?_⟩
  filter_upwards [he] with x hx i
  simp only [remote,linked,fun j => (hx j).1,fun j => (hx j).2,
    sub_left_inj,sub_sub_sub_cancel_right,add_assoc]

theorem routine [IsFiniteMeasure μ] (h : ClockLaw μ τ c) :
    ∀ᵐ x ∂μ, Regular (τ x) (c x) := by
  unfold Regular
  refine ae_all_iff.mpr fun r => ?_
  let E (D : ℕ) (i : ℤ) := {x | remote (τ x) (c x) r D i}
  suffices ht : ∀ᵐ x ∂μ, Thin E x by
    filter_upwards [ht] with x hx q
    obtain ⟨D,hD⟩ := hx q
    refine ⟨D,?_⟩
    filter_upwards [hD] with n hn
    convert hn using 4
    congr 1
  refine thin_ae (E := E) (h.stationary r) ?_ ?_
  · rintro m n hmn x ⟨j,hj,hl⟩
    exact ⟨j,lt_of_le_of_lt (by exact_mod_cast hmn) hj,hl⟩
  filter_upwards [h.growth] with x hx
  exact near hx (c x) r

end ClockLaw

end Directions.BandGap.Lift.Incidence
