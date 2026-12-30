/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalSelector
public import Lift30.Local.LocalCanonical
/-!
# The invariant event that a given real field contains all cross-ratios
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Function
open scoped Classical

namespace Directions.BandGap.Lift.Projective

open Rank
open _root_.Lift30 (crossRatio ratioField)

def active (p : Profile) (j : ℤ) := ∃ i l : ℤ, i ≠ l ∧ p.grid.hit i l = j

def over (K : IntermediateField ℚ ℝ) (p : Profile) : Prop :=
  ∀ i j k l, active p i → active p j → active p k → active p l →
    crossRatio (p.T i) (p.T j) (p.T k) (p.T l) ∈ K

structure Valid (p : Profile) : Prop where
  input : Tail.RankInput p.grid p.V p.U p.T

structure Known (K : IntermediateField ℚ ℝ) (p : Profile) : Prop extends Valid p where
  coeff : over K p

variable {K : IntermediateField ℚ ℝ} {p p' : Profile} {i j k l s : ℤ}

theorem Valid.knows (h : Valid p) :
    Known (ratioField (Tail.time p.grid p.T)) p :=
  ⟨h,fun i j k l hi hj hk hl => _root_.Lift30.crossRatio_mem (Tail.time p.grid p.T)
    ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ ⟨l,hl⟩⟩

theorem active_hit (p : Profile) (he : i ≠ j) : active p (p.grid.hit i j) :=
  ⟨i,j,he,rfl⟩

theorem many (p : Profile) : ∃ z, eligible (active p) z := by
  have h₁ : (0:ℤ) ≠ 1 := by decide
  have h₂ : (0:ℤ) ≠ 2 := by decide
  have h₃ : (0:ℤ) ≠ 3 := by decide
  exact ⟨(p.grid.hit 0 1,p.grid.hit 0 2,p.grid.hit 0 3),
    active_hit p h₁,active_hit p h₂,active_hit p h₃,
    fun h => (by decide : (1:ℤ) ≠ 2) (p.grid.matching h₁ h₂ h),
    fun h => (by decide : (1:ℤ) ≠ 3) (p.grid.matching h₁ h₃ h),
    fun h => (by decide : (2:ℤ) ≠ 3) (p.grid.matching h₂ h₃ h)⟩

structure Shifted (p p' : Profile) (s : ℤ) : Prop where
  labels : ∀ i, active p' i ↔ active p (s+i)
  clock : ∀ i, p'.T i = p.T (s+i) - p.T s

theorem crossRatio_translate (a b c d t : ℝ) :
    crossRatio (a-t) (b-t) (c-t) (d-t) = crossRatio a b c d := by
  simp only [crossRatio,sub_sub_sub_cancel_right]

theorem Shifted.over_iff (h : Shifted p p' s) (K : IntermediateField ℚ ℝ) :
    over K p' ↔ over K p := by
  simp only [over,h.labels,h.clock,crossRatio_translate]
  constructor
  · intro he i j k l
    simpa only [add_sub_cancel] using he (i-s) (j-s) (k-s) (l-s)
  exact fun hh _ _ _ _ => hh _ _ _ _

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → Profile}

theorem active_set (h : Source μ P) (j : ℤ) : MeasurableSet {ω | active (P ω) j} := by
  apply Tail.some_set
  intro i
  apply Tail.some_set
  intro l
  by_cases he : i = l
  · subst l
    simp
  exact (MeasurableSet.const _).inter (measurableSet_eq_fun (h.measurable_hit he) measurable_const)

theorem measurable_over (h : Source μ P) (K : IntermediateField ℚ ℝ) [NumberField K] :
    MeasurableSet {ω | over K (P ω)} := by
  let : Countable K := Countable.of_equiv _ (Module.finBasis ℚ K).equivFun.symm.toEquiv
  have hm (j : ℤ) : Measurable (fun ω => (P ω).T j) := h.ratios.clock j
  have he : MeasurableSet (K : Set ℝ) := (Set.countable_coe_iff.mp inferInstance).measurableSet
  refine Tail.all_set fun i => Tail.all_set fun j => Tail.all_set fun k =>
    Tail.all_set fun l => ?_
  refine (active_set h i).imp ((active_set h j).imp ((active_set h k).imp
    ((active_set h l).imp ?_)))
  exact ((((hm i).sub (hm k)).mul ((hm j).sub (hm l))).div
    (((hm i).sub (hm l)).mul ((hm j).sub (hm k)))) he

end Directions.BandGap.Lift.Projective

