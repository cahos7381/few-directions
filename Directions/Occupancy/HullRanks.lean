module

public import Directions.Occupancy.HullCycle

/-!
# One circuit of the direction ranks from a hull vertex
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Corners

open Grid

variable {S : Finset ℂ} {p : ℂ} {i j k m b x y : ℕ}

def wrapRank (m b x : ℕ) := if x < b then x+m-b else x-b

theorem wrap_lt (hb : b < m) (hx : x < m) : wrapRank m b x < m := by
  unfold wrapRank
  split <;> omega

theorem wrap_zero (m b : ℕ) : wrapRank m b b = 0 := by simp [wrapRank]

theorem wrap_pos (hb : b < m) (hn : x ≠ b) : 0 < wrapRank m b x := by
  unfold wrapRank
  split <;> omega

theorem wrap_order (hb : b < m) (hx : x < m) (_hy : y < m) (hf : Forward b x y) :
    wrapRank m b x < wrapRank m b y := by
  unfold wrapRank Forward at *
  split_ifs <;> omega

def gap (m x y : ℕ) := (if x < y then y-x else y+m-x)-1

theorem gap_circuit (hb : b < m) (hx : x < m) (hy : y < m)
    (hl : wrapRank m b x < wrapRank m b y) :
    gap m x y + 1 = wrapRank m b y - wrapRank m b x := by
  unfold wrapRank at *
  unfold gap
  split_ifs at * <;> omega

theorem gap_inj {z : ℕ} (hx : x < m) (hy : y < m) (hz : z < m)
    (he : gap m x y = gap m x z) : y = z := by
  unfold gap at he
  split_ifs at he <;> omega

namespace Polygon

variable (a : Polygon S)

def index (p : ℂ) (i : ℕ) := wrapRank (slopeSet S).card (a.number p 0) (a.number p i)

theorem unique (hp : p ∈ S) (hij : i < j) (hj : j < S.card)
    (hi' : p ≠ a.v i) (hj' : p ≠ a.v j) : a.number p i ≠ a.number p j := by
  intro he
  have hf := Grid.rank_inj (slopeSet S) (a.slope_here hp (hij.trans hj) hi')
    (a.slope_here hp hj hj') he
  have ht := parallel (a.proj hp (hij.trans hj) hi') (a.proj hp hj hj') hf
  apply a.gen.turn_ne hp (a.mem _ (hij.trans hj)) (a.mem _ hj) hi' hj' (a.ne hij hj)
  simp only [turn,det,sub_re,sub_im] at ht ⊢
  linarith

theorem index_lt (hp : p ∈ S) (h₀ : p ≠ a.v 0) (hi : i < S.card)
    (hi' : p ≠ a.v i) : a.index p i < (slopeSet S).card :=
  wrap_lt (a.number_lt hp (by omega) h₀) (a.number_lt hp hi hi')

theorem index_mono (hp : p ∈ S) (h₀ : p ≠ a.v 0) (hij : i < j) (hj : j < S.card)
    (hi' : p ≠ a.v i) (hj' : p ≠ a.v j) : a.index p i < a.index p j := by
  have hb := a.number_lt hp (by omega) h₀
  by_cases hi : i = 0
  · subst i
    rw [index,wrap_zero]
    exact wrap_pos hb (a.unique hp hij hj hi' hj').symm
  exact wrap_order hb (a.number_lt hp (hij.trans hj) hi') (a.number_lt hp hj hj')
    (a.orderly hp (by omega) hij hj h₀ hi' hj')

def step (p : ℂ) (i : ℕ) := gap (slopeSet S).card (a.number p i) (a.number p (i+1))

theorem step_eq (hp : p ∈ S) (h₀ : p ≠ a.v 0) (hi : i+1 < S.card)
    (hx : p ≠ a.v i) (hy : p ≠ a.v (i+1)) :
    a.step p i+1 = a.index p (i+1) - a.index p i :=
  gap_circuit (a.number_lt hp (by omega) h₀) (a.number_lt hp (by omega) hx)
    (a.number_lt hp hi hy) (a.index_mono hp h₀ (by omega) hi hx hy)

theorem ignore_one (I : Finset ℕ) (p : ℂ) (d : ℕ)
    (hi : ∀ i ∈ I, i+d < S.card) :
    I.card ≤ (I.filter (fun i => p ≠ a.v (i+d))).card + 1 := by
  have hl : (I.filter (fun i => ¬p ≠ a.v (i+d))).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi' j hj'
    obtain ⟨hh,h⟩ := mem_filter.mp hi'
    obtain ⟨gg,g⟩ := mem_filter.mp hj'
    exact Nat.add_right_cancel (a.inject (mem_range.mpr (hi i hh)) (mem_range.mpr (hi j gg))
      ((not_not.mp h).symm.trans (not_not.mp g)))
  have := card_filter_add_card_filter_not (s := I) (fun i => p ≠ a.v (i+d))
  omega

def active (p : ℂ) := ((range (S.card-1)).filter fun i => p ≠ a.v i).filter fun i =>
  p ≠ a.v (i+1)

theorem mem_active : i ∈ a.active p ↔ i+1 < S.card ∧ p ≠ a.v i ∧ p ≠ a.v (i+1) := by
  rw [active,mem_filter,mem_filter,mem_range]
  grind

theorem many_active (p : ℂ) : S.card ≤ (a.active p).card+3 := by
  have h₁ := a.ignore_one (range (S.card-1)) p 0 (fun i hi => by
    have := mem_range.mp hi;omega)
  simp only [card_range,Nat.add_zero] at h₁
  have h₂ := a.ignore_one ((range (S.card-1)).filter fun i => p ≠ a.v i) p 1 (by
    intro i hi
    have := mem_range.mp (mem_filter.mp hi).1;omega)
  unfold active
  omega

end Polygon


namespace Polygon

variable (a : Polygon S)

theorem budget (hp : p ∈ S) (h₀ : p ≠ a.v 0) :
    (∑ i ∈ a.active p, a.step p i) + S.card ≤ (slopeSet S).card + 3 := by
  let e := fun i : ℕ => Ico (a.index p i) (a.index p (i+1))
  have he {i} (hi : i ∈ a.active p) : (e i).card = a.step p i + 1 := by
    obtain ⟨hh,hx,hy⟩ := a.mem_active.mp hi
    rw [Nat.card_Ico,a.step_eq hp h₀ hh hx hy]
  have hd {i j} (hi : i ∈ a.active p) (hj : j ∈ a.active p) (hlt : i < j) :
      Disjoint (e i) (e j) := by
    obtain ⟨_,_,hy⟩ := a.mem_active.mp hi
    obtain ⟨hh,hx,_⟩ := a.mem_active.mp hj
    have hle : a.index p (i+1) ≤ a.index p j := by
      rcases eq_or_lt_of_le (show i+1 ≤ j from hlt) with hij|hij
      · rw [hij]
      exact (a.index_mono hp h₀ hij (by omega) hy hx).le
    exact disjoint_left.mpr fun _ h k =>
      (mem_Ico.mp h).2.not_ge (hle.trans (mem_Ico.mp k).1)
  have hd' : (↑(a.active p) : Set ℕ).PairwiseDisjoint e := by
    intro i hi j hj hn
    rcases lt_or_gt_of_ne hn with h|h
    · exact hd hi hj h
    exact (hd hj hi h).symm
  have hs : (a.active p).biUnion e ⊆ range (slopeSet S).card := by
    intro t ht
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp ht
    obtain ⟨hh,_,hy⟩ := a.mem_active.mp hi
    exact mem_range.mpr ((mem_Ico.mp h).2.trans (a.index_lt hp h₀ hh hy))
  have hh := card_le_card hs
  rw [card_range,card_biUnion hd',sum_congr rfl (fun i hi => he hi),sum_add_distrib,
    sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hh
  have := a.many_active p
  omega

end Polygon

end Corners

end Directions
