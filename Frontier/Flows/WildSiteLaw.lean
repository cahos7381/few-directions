/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildSites

/-!
# Moving anchors for a rank matrix without assuming all pairs cross
-/

@[expose] public section
open Filter MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Ω → Matrix} {X : Ω → ℤ → ℝ}

structure MarkLaw (μ : Measure Ω) (D : Ω → Matrix) (X : Ω → ℤ → ℝ) : Prop where
  marks : ∀ i, Measurable (fun ω => X ω i)
  ranks : ∀ j i, Measurable (fun ω => ((D ω).rank j i:ℝ))
  move : ∀ k, ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
    ∀ᵐ ω ∂μ, ∀ i, X ω (k+i) = X (T ω) i ∧
      ∀ j, (D ω).rank j (k+i) = k+(D (T ω)).rank j i

theorem MarkLaw.stationary (h : MarkLaw μ D X) (z w ε : ℝ) (N : ℕ) :
    Rank.Stationary μ (fun i => {ω | Site (D ω) (X ω) z w ε N i}) := by
  constructor
  · intro i
    change MeasurableSet ({ω | |X ω i-z| ≤ ε} ∩ {ω | Accurate (D ω) i w ε N})
    apply (measurableSet_le (continuous_abs.measurable.comp ((h.marks i).sub measurable_const)) measurable_const).inter
    unfold Accurate
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => (MeasurableSet.const _).imp ?_
    exact measurableSet_le (continuous_abs.measurable.comp
      (((h.ranks j i).sub measurable_const).sub measurable_const))
      measurable_const
  intro k
  obtain ⟨T,ht,hm⟩ := h.move k
  refine ⟨T,ht,?_⟩
  filter_upwards [hm] with ω hw i
  unfold Site Accurate
  rw [(hw i).1]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  rw [(hw i).2 j,Int.cast_add,Int.cast_add,add_sub_add_left_eq_sub]

theorem MarkLaw.windows [IsFiniteMeasure μ] (h : MarkLaw μ D X) :
    ∀ᵐ ω ∂μ, ∀ v : ℤ → ℝ, (D ω).Drifts v → Windows (D ω) (X ω) v := by
  have hs : ∀ᵐ ω ∂μ, RationalWindows (D ω) (X ω) :=
    ae_all_iff.mpr fun z => ae_all_iff.mpr fun w => ae_all_iff.mpr fun ε =>
      ae_all_iff.mpr fun N => (h.stationary z w ε N).both
  filter_upwards [hs] with ω hw v hv
  exact hw.full hv

end Directions.BandGap.Lift.Rank.Wild
