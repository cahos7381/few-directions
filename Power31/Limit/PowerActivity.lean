/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.PredictTwo
public import Frontier.Flows.RichPairs
public import Frontier.Flows.WildReduction
public import Lift30.CapLinear
public import Power31.Limit.StepPaired

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild.Drawing

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw Wiring
open Projection (spot point point_place place_live live Wide pairs Clean pair_iff)

/- A positive proportion of the full physical columns must move a sampled rank,
even when their simultaneous reversal blocks are unbounded. -/

variable {B : ℝ} {P : Finset ℂ} {x y : ℂ}

def awake (B : ℝ) : Set (State B) := {x | ¬hit x.1 0 1 0}

theorem awake_closed (B : ℝ) : IsClosed (awake B) :=
  (IsOpen.preimage (continuous_fst : Continuous (fun x : State B => x.1)) (clopen_hit 0 1 0).2).isClosed_compl

theorem awake_iff {x : State B} (hv : Valid x.1) :
    x ∈ awake B ↔ (system B).rank x 1 0 ≠ 0 := by
  change ¬hit x.1 0 1 0 ↔ (0:ℤ) + disp x.1 (0,0) 1 ≠ 0
  rw [zero_add, ne_eq, disp_iff hv]
  rfl

namespace Sheet

variable (S : Sheet B)

def awakeSites := {w ∈ box S.points | S.state w ∈ awake B}

def captured (K : ℕ) (w : Tail.Window) : Finset (ℂ × ℂ) :=
  let x := S.pointAt w 0
  {x} ×ˢ {y ∈ S.points | x ≠ y ∧ code (y-x) = wrap (S.atTime w 0) ∧
    Rich.occupancy S.points x y < K}

theorem captured_card (K : ℕ) (w : Tail.Window) : (S.captured K w).card ≤ K := by
  let x := S.pointAt w 0
  let Y := {y ∈ S.points | x ≠ y ∧ code (y-x) = wrap (S.atTime w 0) ∧
    Rich.occupancy S.points x y < K}
  change (({x} : Finset ℂ) ×ˢ Y).card ≤ K
  rw [card_product,card_singleton,one_mul]
  rcases Y.eq_empty_or_nonempty with h|⟨y,hy⟩
  · simp [h]
  obtain ⟨_,hne,he,hr⟩ := mem_filter.mp hy
  refine le_trans (card_le_card ?_) ((Rich.mate_count S.points hne).trans hr.le)
  intro z hz
  obtain ⟨hm,_,hz',_⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hm,hz'.trans he.symm⟩

def haul (K : ℕ) := S.awakeSites.biUnion (S.captured K)

theorem haul_card (K : ℕ) : (S.haul K).card ≤ K * S.awakeSites.card := by
  unfold haul
  refine card_biUnion_le.trans ((sum_le_sum (fun w _ => S.captured_card K w)).trans ?_)
  simp [mul_comm]

theorem capture {i j k : ℤ} {K : ℕ} (hs : Swap S.points j i k)
    (hx : point S.points i = x) (hy : point S.points k = y)
    (ha : rank S.points (j+1) i ≠ rank S.points j i)
    (hr : Rich.occupancy S.points x y < K) : (x,y) ∈ S.haul K := by
  let w : Tail.Window := (j,rank S.points j i)
  have htag : S.board.tag w 0 = i := by
    apply (rank_bij S.regular j).1
    simpa [w] using S.rank_tag w 0
  have hp : S.pointAt w 0 = x := by rw [pointAt,htag,hx]
  obtain ⟨hv,hi,hk,_,ht⟩ := swap_info S.regular hs
  obtain ⟨hx',hy',hn,_⟩ := swap_edge S.regular hs
  rw [hx,hy] at ht hn
  rw [hx] at hx'
  rw [hy] at hy'
  have hm : w ∈ S.awakeSites := by
    refine mem_filter.mpr ⟨mem_box.mpr ⟨hv,rank_live S.regular j hi⟩,
      (awake_iff (S.valid_state w)).mpr ?_⟩
    rw [S.rank_at,htag,sub_ne_zero]
    exact ha
  refine mem_biUnion.mpr ⟨w,hm,?_⟩
  simp only [captured,hp,mem_product,mem_singleton,mem_filter,true_and]
  refine ⟨hy',hn,?_,hr⟩
  rw [atTime,show w.1+0=j from add_zero _,←ht]
  rcases lt_or_gt_of_ne (S.regular.re_ne hx' hy' hn) with h|h
  · exact (slope_code h).symm
  rw [slope_symm, code_sub_swap]
  exact (slope_code h).symm

theorem swapped_pair (hp : (x,y) ∈ Projection.pairs S.points) :
    ∃ i k j, point S.points i = x ∧ point S.points k = y ∧ Swap S.points j i k := by
  obtain ⟨hx,hy,hn,ht⟩ := (pair_iff S.regular).mp hp
  have hmem : slope x y ∈ slopeSet S.points := by
    rcases lt_or_gt_of_ne (S.regular.re_ne hx hy hn) with h|h
    · exact slope_mem hx hy h
    rw [slope_symm]
    exact slope_mem hy hx h
  obtain ⟨h₁,h₂⟩ := (rank_range hmem).mpr ht
  let j : ℤ := (tick S.points x y:ℤ) - Projection.Raw.first S.points
  have hj : valid S.points j := by unfold valid j tick; omega
  refine ⟨_,_,j,point_place S.regular hx,point_place S.regular hy,
    swap_of_edge S.regular hj (place_live S.regular _ hx) (place_live S.regular _ hy) ?_⟩
  rw [point_place S.regular hx,point_place S.regular hy]
  refine ⟨hx,hy,hn,?_⟩
  rw [column_eq hj]
  unfold j tick
  omega

set_option maxHeartbeats 700000 in
theorem load_bound (K : ℕ) :
    (Projection.pairs S.points).card ≤ (Rich.richPairs S.points K).card + 2*K*S.awakeSites.card := by
  have hsub : Projection.pairs S.points ⊆ Rich.richPairs S.points K ∪
      (S.haul K ∪ (S.haul K).image Prod.swap) := by
    rintro ⟨x,y⟩ he
    by_cases hr : K ≤ Rich.occupancy S.points x y
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp he).1,hr⟩)
    obtain ⟨i,k,j,hx,hy,hs⟩ := S.swapped_pair he
    apply mem_union_right
    by_cases hm : rank S.points (j+1) i = rank S.points j i
    · have hm' : rank S.points (j+1) k ≠ rank S.points j k := by
        intro hk
        rcases hs with ⟨hl,hu⟩|⟨hl,hu⟩ <;> omega
      have hsymm : Rich.occupancy S.points y x = Rich.occupancy S.points x y := by
        simp only [Rich.occupancy, Set.insert_comm y x]
      exact mem_union_right _ (mem_image.mpr ⟨(y,x),S.capture hs.symm hy hx hm'
        (hsymm.trans_lt (lt_of_not_ge hr)),rfl⟩)
    exact mem_union_left _ (S.capture hs hx hy hm (lt_of_not_ge hr))
  have hc := (card_le_card hsub).trans (card_union_le ..)
  have hc' := card_union_le (S.haul K) ((S.haul K).image Prod.swap)
  have hi : ((S.haul K).image Prod.swap).card ≤ (S.haul K).card := card_image_le
  linarith only [hc,hc',hi,S.haul_card K]

theorem active_mass {b : ℕ} (hn : 2 ≤ S.points.card) (hs : 144*b ≤ S.points.card)
    (hb : LineBound S.points b) (hw : Wide S.points) :
    S.points.card^2 ≤ 524288*S.awakeSites.card := by
  have hh := Rich.richPairs_size hb (show 0 < 32768 by decide)
  have h₁ := S.load_bound 32768
  have h₂ := Nat.mul_le_mul_right S.points.card hs
  have ht := Nat.mul_le_mul_left S.points.card (show S.points.card ≤ 2*(S.points.card-1) by omega)
  unfold Wide at hw
  linarith only [hh,h₁,h₂,ht,hw]

theorem count_supply {b : ℕ} (hn : 2 ≤ S.points.card) (hs : 144*b ≤ S.points.card)
    (hb : LineBound S.points b) (hw : Wide S.points) :
    S.points.card ≤ 524288*count S.points := by
  have hh := S.active_mass hn hs hb hw
  have ha : S.awakeSites ⊆ box S.points := filter_subset ..
  have hk := card_le_card ha
  rw [box_card] at hk
  apply le_of_mul_le_mul_right _ (show 0 < S.points.card by omega)
  rw [← pow_two,mul_assoc]
  exact hh.trans (Nat.mul_le_mul_left _ hk)

end Sheet
end Directions.BandGap.Lift.Rank.Wild.Drawing
