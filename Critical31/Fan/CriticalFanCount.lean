/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Fan.CriticalFanCycle

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Counting all points by distinct occupied lines in a half-fan. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

theorem paired_signed : z ∈ paired P v ↔ z ∈ P ∧ ∃ a : ℝ, a ≠ 0 ∧ z = a • v := by
  constructor
  · intro hz
    rcases mem_union.mp hz with hz|hz
    · obtain ⟨hz,a,ha,he⟩ := mem_rayPts.mp hz
      rw [zero_add] at he
      exact ⟨hz,a,ha.ne',he⟩
    obtain ⟨hz,a,ha,he⟩ := mem_rayPts.mp hz
    rw [zero_add,smul_neg,←neg_smul] at he
    exact ⟨hz,-a,neg_ne_zero.mpr ha.ne',he⟩
  rintro ⟨hz,a,ha,rfl⟩
  rcases ha.lt_or_gt with hl|hl
  · exact mem_union_right _ (mem_rayPts.mpr ⟨hz,-a,neg_pos.mpr hl,by simp⟩)
  exact mem_union_left _ (mem_rayPts.mpr ⟨hz,a,hl,(zero_add _).symm⟩)

theorem paired_zero (P : Finset ℂ) (hv : v ≠ 0) : 0 ∉ paired P v := by
  intro he
  obtain ⟨_,a,ha,hh⟩ := paired_signed.mp he
  exact smul_ne_zero ha hv hh.symm

theorem paired_exact (ho : Balanced P 0) (hv : v ≠ 0) :
    (paired P v).card = 2 * (radii P v).card := by
  have hd : Disjoint (rayPts P 0 v) (rayPts P 0 (-v)) := by
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨_,a,ha,he⟩ := mem_rayPts.mp hz
    obtain ⟨_,b,hb,hf⟩ := mem_rayPts.mp hw
    rw [zero_add] at he
    rw [zero_add,smul_neg,←neg_smul] at hf
    have := (smul_left_inj hv).mp (he.symm.trans hf)
    linarith
  rw [paired,card_union_of_disjoint hd,←ho.opposite _ hv,radii_card P hv,two_mul]

theorem paired_disjoint (P : Finset ℂ) (hd : det v w ≠ 0) :
    Disjoint (paired P v) (paired P w) := by
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨_,a,ha,he⟩ := paired_signed.mp hz
  obtain ⟨_,b,hb,hf⟩ := paired_signed.mp hw
  have hh : a * det v w = det z w := by
    rw [he]
    simp only [det,smul_re,smul_im,smul_eq_mul]
    ring
  rw [hf] at hh
  apply mul_ne_zero ha hd
  rw [hh]
  simp only [det,smul_re,smul_im,smul_eq_mul]
  ring

namespace HalfFan

variable (H : HalfFan P)

theorem disjoint (hi : i < H.s) (hj : j < H.s) (hne : i ≠ j) :
    Disjoint (paired P (H.v i)) (paired P (H.v j)) := by
  rcases hne.lt_or_gt with hl|hl
  · exact paired_disjoint P (H.order _ _ hl hj).ne'
  exact (paired_disjoint P (H.order _ _ hl hi).ne').symm

theorem partition (ho : Balanced P 0) :
    P = insert 0 ((range H.s).biUnion fun i => paired P (H.v i)) := by
  ext z
  rw [mem_insert,mem_biUnion]
  constructor
  · intro hz
    by_cases he : z = 0
    · exact Or.inl he
    obtain ⟨i,hi,a,ha⟩ := H.cover _ hz he
    exact Or.inr ⟨i,mem_range.mpr hi,paired_signed.mpr
      ⟨hz,a,fun hh => he (by simp [ha,hh]),ha⟩⟩
  rintro (rfl|⟨i,_,hz⟩)
  · exact ho.mem
  exact (paired_signed.mp hz).1

theorem count (ho : Balanced P 0) :
    P.card = 2 * (∑ i ∈ range H.s, (radii P (H.cycle i)).card) + 1 := by
  let R := fun i => paired P (H.v i)
  have hn : 0 ∉ (range H.s).biUnion R := by
    intro he
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp he
    exact paired_zero P (H.ne _ (mem_range.mp hi)) hz
  have hd : (↑(range H.s) : Set ℕ).PairwiseDisjoint R :=
    fun _ hi _ hj he => H.disjoint (mem_range.mp hi) (mem_range.mp hj) he
  apply Eq.trans (congrArg Finset.card (H.partition ho))
  rw [card_insert_of_notMem hn,card_biUnion hd,mul_sum]
  apply congrArg (· + 1)
  apply sum_congr rfl
  intro i hi
  rw [H.cycle_first (mem_range.mp hi)]
  exact paired_exact ho (H.ne _ (mem_range.mp hi))

def ordered (h : Critical P) (ho : Balanced P 0) : OrderedFan P where
  s := H.s
  e := H.cycle
  two := H.two h
  ne := H.cycle_ne (by have := H.two h;omega)
  turn := H.cycle_turn (by have := H.two h;omega)
  order := H.cycle_order (by have := H.two h;omega)
  live := H.cycle_live ho (by have := H.two h;omega)
  cover _ := H.cycle_cover
  count := H.count ho

end HalfFan

end Directions.Critical
