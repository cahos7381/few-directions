/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.Conic.WireLevel
public import Directions.Reduction.UngarSlots
public import Lift30.Background.Rigidity.Escape28Gap
public import Lift30.Ranks.RankDiagram

/-!
# The consecutive block of directions with slopes in the closed unit interval
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Projection.Raw

open Wiring Grid Escape28.Clock

variable {P : Finset ℂ} {x y : ℂ} {t : ℝ} {j l : ℤ}

def first (P : Finset ℂ) := Grid.rank (slopeSet P) (-1)

def count (P : Finset ℂ) := ((slopeSet P).filter fun t => |t| ≤ 1).card

def valid (P : Finset ℂ) (j : ℤ) := 0 ≤ j ∧ j < count P

def column (P : Finset ℂ) (j : ℤ) := first P + min j.toNat (count P)

def time (P : Finset ℂ) (j : ℤ) : ℝ :=
  if j < 0 then -1 else if j < count P then dir (slopeSet P) (column P j) else 1

theorem end_eq (P : Finset ℂ) :
    first P + count P = ((slopeSet P).filter fun t => t ≤ 1).card := by
  let L := (slopeSet P).filter fun t => t < -1
  let B := (slopeSet P).filter fun t => |t| ≤ 1
  have hu : L ∪ B = (slopeSet P).filter fun t => t ≤ 1 := by
    ext t
    simp only [L,B,mem_union,mem_filter,abs_le]
    constructor
    · rintro (⟨ht,hl⟩|⟨ht,_,hl⟩)
      · exact ⟨ht,by linarith⟩
      exact ⟨ht,hl⟩
    rintro ⟨ht,hl⟩
    rcases lt_or_ge t (-1) with hh|hh
    · exact .inl ⟨ht,hh⟩
    exact .inr ⟨ht,hh,hl⟩
  have hd : Disjoint L B := by
    apply disjoint_left.mpr
    intro t ht hb
    exact (mem_filter.mp ht).2.not_ge (abs_le.mp (mem_filter.mp hb).2).1
  rw [← hu,card_union_of_disjoint hd]
  rfl

theorem end_le (P : Finset ℂ) : first P + count P ≤ (slopeSet P).card := by
  rw [end_eq]
  exact card_le_card (filter_subset ..)

theorem count_le (P : Finset ℂ) : count P ≤ (codes P).card :=
  (Nat.le_add_left _ _).trans ((end_le P).trans card_image_le)

theorem rank_range (ht : t ∈ slopeSet P) :
    (first P ≤ Grid.rank (slopeSet P) t ∧
      Grid.rank (slopeSet P) t < first P + count P) ↔ |t| ≤ 1 := by
  rw [end_eq,abs_le]
  constructor
  · rintro ⟨hl,hr⟩
    refine ⟨le_of_not_gt (fun hh => hl.not_gt (rank_strict ht hh)),?_⟩
    by_contra! hh
    exact hr.not_ge (card_le_card (fun i hi => mem_filter.mpr
      ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans_lt hh⟩))
  rintro ⟨hl,hr⟩
  refine ⟨rank_mono _ hl,?_⟩
  apply card_lt_card
  refine ⟨fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,
    (mem_filter.mp hi).2.le.trans hr⟩,?_⟩
  intro hs
  exact (lt_irrefl _) (mem_filter.mp (hs (mem_filter.mpr ⟨ht,hr⟩))).2

theorem column_eq (hj : valid P j) : column P j = first P + j.toNat := by
  unfold column
  rw [min_eq_left (show j.toNat ≤ count P by obtain ⟨_,_⟩ := hj; omega)]

theorem column_succ (hj : valid P j) : column P (j+1) = column P j + 1 := by
  unfold column
  obtain ⟨_,_⟩ := hj
  omega

theorem column_fixed (hj : ¬valid P j) : column P (j+1) = column P j := by
  unfold column
  unfold valid at hj
  omega

theorem column_lt (hj : valid P j) : column P j < (slopeSet P).card := by
  have he := end_le P
  unfold column
  obtain ⟨_,_⟩ := hj
  omega

theorem valid_time (hj : valid P j) :
    time P j = dir (slopeSet P) (column P j) := by
  rw [time,ite_eq_right hj.1.not_gt,ite_eq_left hj.2]

theorem time_spec (hj : valid P j) :
    time P j ∈ slopeSet P ∧ Grid.rank (slopeSet P) (time P j) = column P j := by
  rw [valid_time hj]
  exact dir_spec (column_lt hj)

theorem bounded (P : Finset ℂ) (j : ℤ) : |time P j| ≤ 1 := by
  by_cases hj : valid P j
  · obtain ⟨ht,hr⟩ := time_spec hj
    rw [← rank_range ht,hr,column_eq hj]
    obtain ⟨_,_⟩ := hj
    omega
  unfold time
  split
  · norm_num
  split
  · unfold valid at hj
    omega
  norm_num

theorem strict (hj : valid P j) (hl : valid P l) (he : j < l) :
    time P j < time P l := by
  by_contra! hn
  have hr := rank_mono (slopeSet P) hn
  rw [(time_spec hj).2,(time_spec hl).2,column_eq hj,column_eq hl] at hr
  have hn' := hj.1
  omega

theorem edge_time (hj : valid P j) (he : Edge P (column P j) x y) :
    time P j = slope x y := by
  rw [valid_time hj,← he.at_tick]
  exact dir_rank he.mem


end Directions.BandGap.Lift.Rank.Projection.Raw
