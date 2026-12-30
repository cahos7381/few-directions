/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.ProjectionSite

/-!
# A prev bound for the number of columns and exchange sites
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Projection

open Wiring

variable {P : Finset ℂ} {x y : ℂ} {i j k a : ℤ}

theorem touches_bound (hp : Clean P) : (touches P).card ≤ 2*(crossings P).card := by
  let up := fun w : ℤ × ℤ => (w.1,w.2+1)
  have hs : touches P ⊆ crossings P ∪ (crossings P).image up := by
    rintro ⟨j,a⟩ h
    obtain ⟨i,k,hs,ha⟩ := (show Touch P j a from (mem_filter.mp h).2)
    have he := (swap_positions hp hs).2.2
    rcases abs_eq (by norm_num : (0:ℤ) ≤ 1) |>.mp he with hh|hh
    · apply mem_union_right
      exact mem_image.mpr ⟨(j,a-1),site_mem hp ⟨k,i,hs.symm,by omega,by omega⟩,
        by simp [up]⟩
    exact mem_union_left _ (site_mem hp ⟨i,k,hs,ha,by omega⟩)
  have hh := (card_le_card hs).trans (card_union_le ..)
  exact hh.trans ((add_le_add le_rfl card_image_le).trans_eq (two_mul _).symm)

theorem Wide.crossings_mass (hw : Wide P) (hp : Clean P) :
    P.card*(P.card-1) ≤ 4*(crossings P).card := by
  unfold Wide at hw
  rw [← touches_card hp] at hw
  linarith only [hw,touches_bound hp]

theorem Wide.count_lower (hw : Wide P) (hp : Clean P) : P.card-1 ≤ 2*count P := by
  have hb := card_le_card (show touches P ⊆ box P from filter_subset ..)
  rw [box_card,touches_card hp] at hb
  by_cases h : 0 < P.card
  · apply le_of_mul_le_mul_right _ h
    rw [mul_comm (P.card-1),mul_assoc]
    exact hw.trans (Nat.mul_le_mul_left _ hb)
  omega

theorem locate_swap (hp : Clean P) (hs : Swap P j i k) :
    locate P (point P i,point P k) = (j,rank P j i) := by
  have he := swap_edge hp hs
  simp only [locate,index,he.at_tick,rank_eq (swap_live hp hs).1,Prod.mk.injEq,and_true]
  rw [column_eq (swap_valid hs)]
  have := (swap_valid hs).1
  omega

theorem swap_index (hp : Clean P) (hs : Swap P j i k) :
    index P (point P i) (point P k) = j :=
  congrArg Prod.fst (locate_swap hp hs)

theorem swap_index_of_valid (hp : Clean P) (hi : live P i) (hk : live P k)
    (hne : i ≠ k) (hj : valid P (index P (point P i) (point P k))) :
    Swap P (index P (point P i) (point P k)) i k := by
  apply swap_of_edge hp hj hi hk
  refine ⟨(point_spec hp hi).1,(point_spec hp hk).1,
    fun hh => hne (point_injective hp hi hk hh),?_⟩
  rw [column_eq hj]
  have hn := hj.1
  unfold index at hn ⊢
  omega

end Directions.BandGap.Lift.Rank.Projection

