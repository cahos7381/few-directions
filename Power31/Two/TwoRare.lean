/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShadePower
public import Frontier.Flows.PredictTwo
public import Power31.Two.TwoObserver

/-!
# A common subpower cutoff for every fixed six-point packet
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
namespace Drawing

variable {B : ℝ}

open Wiring
open Projection (spot)


open Shelves
variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)} {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}
  {D L k C j : ℕ}

theorem ThinTraces.subsets (ht : ThinTraces P) (hb : Boards P B) (C : ℕ) :
    ∀ᶠ n in atTop, SmallTraces (P n) (P n).card C := by
  filter_upwards [ht (C+1),hb.size.eventually (eventually_gt_atTop (C*11))]
    with n hn hg
  intro U hu hU ho
  by_cases hh : 11 ≤ U.card
  · obtain ⟨X,hx,h₁⟩ := Observers.extend hu ho
    have h₂ := hn _ hx (Duo.full_general hx hU h₁ hh)
    have h₃ := (Nat.mul_le_mul_left (C+1) (card_le_card h₁)).trans h₂
    rw [add_mul,one_mul] at h₃
    omega
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_of_not_ge hh)) hg

theorem slow_diagonal {A : ℕ → ℕ → Prop} (ha : ∀ j, ∀ᶠ n in atTop, A n j) :
    ∃ f, Tendsto f atTop atTop ∧ ∀ᶠ n in atTop, A n (f n) := by
  let f := fun n => Nat.findGreatest (A n) n
  refine ⟨f,tendsto_atTop.mpr fun j => ?_,?_⟩
  · filter_upwards [ha j,eventually_ge_atTop j] with n hn hle
    exact Nat.le_findGreatest hle hn
  filter_upwards [ha 0] with n hn
  exact Nat.findGreatest_spec (Nat.zero_le _) hn

structure Remote (P : ℕ → Finset ℂ) (l R : ℕ → ℕ) : Prop where
  deep : Tendsto l atTop atTop
  grows : Tendsto R atTop atTop
  slow : Subpower R (fun n => (P n).card)
  rare : ∀ q : ℕ, ∀ᶠ n in atTop,
    q*(Shelves.packets (P n) (l n) (l n) (R n-1)).card ≤ (P n).card^2

theorem SlowLines.remote (hl : SlowLines P D) (ht : ThinTraces P) (hb : Boards P B) :
    ∃ l R, Remote P l R := by
  obtain ⟨b,hm,hb'⟩ := hl.bound
  let r (n j : ℕ) := rootBound j (P n).card
  have hh (j : ℕ) : ∀ᶠ n in atTop, j < r n j ∧
      j*(Shelves.packets (P n) j j (r n j)).card ≤ (P n).card^2 := by
    obtain ⟨J,C,h⟩ := Shelves.remote j D j (j+1) (Nat.succ_pos _)
    filter_upwards [ht.subsets hb C,hb' J,
      hb.size.eventually (eventually_ge_atTop ((j+1)^(8*(j+1)))),
      hb.size.eventually (eventually_gt_atTop (j^(j+1)))] with n hg hn hs hr
    have hr' : (P n).card ≤ r n j^(j+1) := Nat.find_spec (exists_root j (P n).card)
    exact ⟨(Nat.pow_lt_pow_iff_left (Nat.succ_ne_zero _)).mp (hr.trans_le hr'),
      (h (hb.regular n) (hm n) hg (hl.count n) hr' hs hn).le⟩
  obtain ⟨l,hL,h⟩ := slow_diagonal (A:=fun n j =>
    j < r n j ∧ j*(Shelves.packets (P n) j j (r n j)).card ≤ (P n).card^2) hh
  let R := fun n => r n (l n)+1
  have hs : Subpower (fun n => r n (l n)-1) (fun n => (P n).card) := by
    intro k
    filter_upwards [h,hL.eventually (eventually_ge_atTop k)] with n hn hk
    have he : r n (l n)-1 < r n (l n) := by omega
    have h' := small_root (L:=l n) (N:=(P n).card) he
    rcases Nat.eq_zero_or_pos (r n (l n)-1) with h₀|h₀
    · have hz : (r n (l n)-1)^k ≤ 1 :=
        (Nat.pow_le_pow_left (show r n (l n)-1 ≤ 1 by omega) _).trans_eq (one_pow k)
      exact hz.trans_lt (lt_of_lt_of_le (by decide) (hb.large n))
    exact lt_of_le_of_lt (Nat.pow_le_pow_right h₀ (hk.trans (Nat.le_succ _))) h'
  refine ⟨l,R,hL,?_,subpower_shift hb.size hs 2 ?_,?_⟩
  · apply tendsto_atTop_mono' _ _ hL
    filter_upwards [h] with n hn
    exact hn.1.le.trans (Nat.le_succ _)
  · exact Eventually.of_forall fun n => by unfold R;omega
  intro q
  filter_upwards [h,hL.eventually (eventually_ge_atTop q)] with n hn hq
  unfold R
  rw [Nat.add_sub_cancel]
  exact (Nat.mul_le_mul_right _ hq).trans hn.2

end Drawing

end Directions.BandGap.Lift.Rank.Wild
