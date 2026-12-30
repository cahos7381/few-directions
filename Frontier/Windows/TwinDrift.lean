/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.DuoGoal

/-!
# Two distinct drifts force an intervening particle from far outside the initial interval
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*} {P : Flow Ω} {ω : Ω} {i j k x y : ℤ}
  {N T K m C : ℕ}

theorem rank_gap (hd : P.Travelling ω) (hv : P.speed ω y < P.speed ω x) :
    ∃ C : ℕ, 4 ≤ C ∧ ∀ᶠ T : ℕ in atTop,
      P.rank ω T y + 8*(↑(T/C:ℕ):ℤ) + 1 < P.rank ω T x := by
  obtain ⟨c,hc⟩ := exists_nat_gt (10/(P.speed ω x - P.speed ω y))
  let C := c+4
  have hc' : 0 < C := by unfold C;omega
  have hh : 10/(P.speed ω x - P.speed ω y) < (C:ℝ) :=
    hc.trans_le (by exact_mod_cast (show c ≤ C by unfold C;omega))
  rw [div_lt_iff₀ (sub_pos.mpr hv)] at hh
  have hu := ((hd x).sub (hd y)).const_mul (C:ℝ)
  have ht := (hu.eventually_const_lt hh).filter_mono atTop_le_cofinite
  refine ⟨C,by unfold C;omega,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht,eventually_gt_atTop C]
    with T hT hn
  have ht' : 0 < (↑(T:ℤ):ℝ) := by exact_mod_cast (hc'.trans hn)
  rw [← mul_div_assoc,lt_div_iff₀ ht'] at hT
  have ha : (10:ℤ)*T < (C:ℤ)*(P.rank ω T x-P.rank ω T y) := by exact_mod_cast hT
  have hb : (C:ℤ)*(↑(T/C:ℕ):ℤ) ≤ T := by
    exact_mod_cast Nat.mul_div_le T C
  by_contra! h
  have hx := mul_le_mul_of_nonneg_left h (show 0 ≤ (C:ℤ) by positivity)
  linarith

theorem rank_outside (P : Flow Ω) (ω : Ω) (T : ℕ) {m : ℕ}
    (h : P.rank ω T y + 8*(m:ℤ) + 1 < P.rank ω T x) :
    ∃ k, k ∉ Tail.axis (4*m) ∧ P.rank ω T y ≤ P.rank ω T k ∧ P.rank ω T k ≤ P.rank ω T x := by
  let U := Icc (P.rank ω T y) (P.rank ω T x)
  have hl : (Tail.axis (4*m)).card < U.card := by
    rw [Tail.size_axis,Int.card_Icc]
    omega
  by_contra! hn
  apply hl.not_ge
  apply le_trans _ (card_image_le (s := Tail.axis (4*m)) (f := P.rank ω T))
  apply card_le_card
  intro a ha
  obtain ⟨k,rfl⟩ := (P.bij ω T).2 a
  exact mem_image.mpr ⟨k,by_contra fun hk => (hn k hk (mem_Icc.mp ha).1).not_ge
    (mem_Icc.mp ha).2,rfl⟩

end Flow

end Directions.BandGap.Lift.Rank.Wild
