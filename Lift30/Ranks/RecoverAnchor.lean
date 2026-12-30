/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RecoverIndex

/-!
# Intrinsic horizontal cut values and covariance
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Function

namespace Gauge
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Flow Ω}
  {σ τ v w : ℤ → ℝ} {e : ℤ ≃ ℤ} {r : ℝ} {a b : ℝ}
  {V : Ω → ℤ → ℝ}


def side (σ v : ℤ → ℝ) (r : ℝ) : Set ℝ := {y | ∃ i, r < σ i ∧ v i = y}

def admissible (σ v : ℤ → ℝ) (r : ℝ) :=
  (∃ i, r < σ i) ∧ ∃ j, ∀ k, r < σ k → v k ≤ v j

def anchor (σ v : ℤ → ℝ) (r : ℝ) :=
  if admissible σ v r then sSup (side σ v r) else 0

theorem good (h : Opposite v σ) {i j : ℤ} (hi : σ i < r) (hj : r < σ j) :
    admissible σ v r :=
  ⟨⟨j,hj⟩,i,fun _ hk => (h (hi.trans hk)).le⟩

theorem upper_side (hg : admissible σ v r) :
    IsLUB (side σ v r) (anchor σ v r) := by
  rw [anchor,ite_eq_left hg]
  obtain ⟨⟨i,hi⟩,j,hj⟩ := hg
  apply isLUB_csSup
  · exact ⟨v i,i,hi,rfl⟩
  refine ⟨v j,?_⟩
  rintro _ ⟨k,hk,rfl⟩
  exact hj k hk

theorem below (h : admissible σ v r) {i : ℤ} (hi : r < σ i) :
    v i ≤ anchor σ v r :=
  (upper_side h).1 ⟨i,hi,rfl⟩

theorem above (h : admissible σ v r) {u : ℝ} (hu : ∀ i, r < σ i → v i ≤ u) :
    anchor σ v r ≤ u := by
  apply (upper_side h).2
  rintro _ ⟨i,hi,rfl⟩
  exact hu i hi

theorem anchor_move (h : admissible σ v r) (g : admissible τ w r)
    (hs : ∀ i, τ (e i) = σ i) (ha : 0 < a) (hw : ∀ i, w (e i) = a*v i+b) :
    anchor τ w r = a*anchor σ v r+b := by
  apply le_antisymm
  · apply above g
    intro j hj
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [hs] at hj
    rw [hw]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (below h hj) ha.le) _
  rw [← le_sub_iff_add_le,mul_comm,← le_div_iff₀ ha]
  refine above h fun i hi => ?_
  rw [le_div_iff₀ ha,mul_comm,le_sub_iff_add_le,← hw]
  exact below g (by rwa [hs])

theorem measurable_admissible (hs : F.Stationary μ) (hv : ∀ i, Measurable fun x => V x i)
    (r : ℝ) : MeasurableSet {x | admissible (F.speed x) (V x) r} := by
  simp only [admissible,Set.ofPred_and,Set.ofPred_exists]
  refine (MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
    (hs.measurable_speed i)).inter (MeasurableSet.iUnion fun j => ?_)
  simp only [imp_iff_not_or,Set.ofPred_forall,Set.ofPred_or]
  exact MeasurableSet.iInter fun k =>
    (measurableSet_lt measurable_const (hs.measurable_speed k)).compl.union
      (measurableSet_le (hv k) (hv j))

theorem measurable_anchor (hs : F.Stationary μ) (hv : ∀ i, Measurable fun x => V x i)
    (r : ℝ) : Measurable fun x => anchor (F.speed x) (V x) r := by
  refine measurable_of_Ioi fun u => ?_
  have he : (fun x => anchor (F.speed x) (V x) r) ⁻¹' Set.Ioi u =
      ({x | admissible (F.speed x) (V x) r} ∩ {x | ∃ i, r < F.speed x i ∧ u < V x i}) ∪
      ({x | admissible (F.speed x) (V x) r}ᶜ ∩ {_x | u < 0}) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_Ioi,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,
      Set.mem_ofPred]
    by_cases hx : admissible (F.speed x) (V x) r
    · simp only [hx,true_and,not_true_eq_false,false_and,or_false]
      constructor
      · intro h
        by_contra! hi
        exact h.not_ge (above hx hi)
      rintro ⟨i,hi,hj⟩
      exact hj.trans_le (below hx hi)
    simp [anchor,hx]
  rw [he,Set.ofPred_exists]
  have hm := measurable_admissible hs hv r
  exact (hm.inter (MeasurableSet.iUnion fun i =>
    (measurableSet_lt measurable_const (hs.measurable_speed i)).inter
      (measurableSet_lt measurable_const (hv i)))).union (hm.compl.inter (.const _))

end Gauge

end Directions.BandGap.Lift.Rank
