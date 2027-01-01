/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.BandRange

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

def stock (x : State B) (L : ℝ) (d K : ℕ) : Set (labels x L) :=
  {a | Column.Heavy L d K (Column.row x a)}

def exposed (a : labels x L) (p : people x L) := high x L p-whenAt x L a*along x L p

theorem exposed_eq (hx : Normal x) (h : joins x L p q a) : exposed a p = exposed a q := by
  unfold exposed
  linear_combination hx.cross h

def Seen (x : State B) (L : ℝ) (n : ℕ) : Prop :=
  ∀ a : labels x L, |whenAt x L a| ≤ 2*n → ∀ p : people x L,
    (system B).rank x a p ∈ Tail.axis n → |exposed a p| ≤ 3/2*n

theorem seen (hx : Anchored x) (ha : Adequate x L) : ∀ᶠ n : ℕ in atTop, Seen x L n := by
  filter_upwards [time_range hx.toNormal 2,hx.uniform 3 (show (0:ℝ) < 1/2 by norm_num)]
    with n ht hr a hh p hp
  have h₀ := axis_le_real.mp hp
  have h₁ : |(a.val:ℝ)| ≤ 3*n := by linarith only [ht a hh]
  have h₂ := compare (hr a h₁ p (.inl (by linarith))) h₀
  rw [coefficient ha.pos,abs_mul,abs_of_pos ha.pos] at h₂
  apply (le_mul_of_one_le_left (abs_nonneg _) ha.one).trans
  unfold exposed whenAt
  linarith only [h₂]

theorem stock_pair (hs : Seen x L n) (hk : K ≤ n)
    (ha : a ∈ stock x L d K) (ht : |whenAt x L a| ≤ 2*n)
    {U : Finset (people x L)} (hu : 8*(d+1)*U.card < n) :
    ∃ p q, p ∉ U ∧ q ∉ U ∧ joins x L p q a ∧
      _root_.Lift30.Second.level K ≤ |along x L p-along x L q| ∧
      |exposed a p| ≤ 3/2*n ∧ |exposed a q| ≤ 3/2*n := by
  let f : people x L → ℤ := fun p => (system B).rank x a p
  obtain ⟨i,hi,j,hj,hi',hj',he,hh⟩ :=
    ha.2 n hk (U.image f) (lt_of_le_of_lt (Nat.mul_le_mul_left _ card_image_le) hu)
  obtain ⟨i,rfl⟩ := ((system B).bij x a).2 i
  obtain ⟨j,rfl⟩ := ((system B).bij x a).2 j
  obtain ⟨hp,hq,he⟩ := (Column.link_row x a i j).mp he
  let p : people x L := ⟨i,hp⟩
  let q : people x L := ⟨j,hq⟩
  rw [Column.scale_row,Column.scale_row] at hh
  exact ⟨p,q,fun h => hi' (mem_image_of_mem f h),fun h => hj' (mem_image_of_mem f h),he,hh,
    hs a ht p hi,hs a ht q hj⟩

theorem low (p : people x L) (a : labels x L) :
    |high x L p| ≤ |exposed a p|+|whenAt x L a| := by
  have hb := abs_add_le (exposed a p) (whenAt x L a * along x L p)
  rw [exposed,sub_add_cancel,abs_mul] at hb
  exact hb.trans (add_le_add le_rfl
    (mul_le_of_le_one_right (abs_nonneg _) (along_lt ..).le))

theorem seed_finite (hx : Normal x) (W : Set (labels x L)) (R : ℝ) :
    (Exact.Seeds (whenAt x L) W R).Finite := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨n,hn,hR⟩ := ((time_range hx 1).and (ht.eventually (eventually_ge_atTop R))).exists
  apply ((Tail.axis (2*n)).finite_toSet.preimage
    (show Set.InjOn (Subtype.val : labels x L → ℤ) _ from Subtype.val_injective.injOn)).subset
  intro a ha
  apply axis_le_real.mpr
  push_cast
  have hh := hn a (by rw [one_mul]; exact ha.2.trans hR)
  linarith only [hh]

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
