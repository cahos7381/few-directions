/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatAtlas

/-!
# Passing finite size thresholds on a sequence of boards
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.TwoObserver.Selection

open Wiring Rank.Projection


variable {P X Y U V : Finset ℂ} {E F G Z U₀ V₀ : Finset (ℂ × ℂ)} {e f g : ℂ × ℂ}
  {K D C S N A d J B W I b c k L T H R M i j t q l m a s : ℕ} {r : ℤ} {x y u v p w : ℂ}

open Angles Shelves
variable {α β : Type*} {z : ℂ} {r₀ w₀ : ℝ} {p₀ : ℂ → ℝ}

open Rank.Wild.Drawing

theorem absorb (h : C ≤ R) (hs : R^4 ≤ N) : (C*R)^2 ≤ N := by
  apply le_trans _ hs
  rw [show 4=2*2 by decide,pow_mul,sq R]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) _

theorem moderate (h : 0 < R) (hc : 4*q*K*5 ≤ R) (hs : R^4 ≤ N) :
    (4*q*(K*(2*(2*R)+1)))^2 ≤ N := by
  apply le_trans _ (absorb hc hs)
  apply Nat.pow_le_pow_left
  calc
    _ ≤ 4*q*(K*(5*R)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

def reachStart (C K q : ℕ) := C*q*(2*K*5)+1

theorem fourth_root (hn : reachStart C K q^4 < N) :
    N ≤ rootBound 3 N^4 ∧ (C*(q*fringe K (rootBound 3 N)))^2 ≤ N := by
  let W := rootBound 3 N
  have hw : N ≤ W^4 := Nat.find_spec (exists_root 3 N)
  have h₀ := (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp (hn.trans_le hw)
  have hp : 0 < W-1 := by unfold reachStart at h₀;omega
  have hh : C*q*(2*K*5) ≤ W-1 := by unfold reachStart at h₀;omega
  have hs : (W-1)^4 < N := small_root (L:=3) (by change W-1 < W;omega)
  refine ⟨hw,le_trans ?_ (absorb hh hs.le)⟩
  apply Nat.pow_le_pow_left
  change C*(q*fringe K W) ≤ _
  calc
    _ ≤ C*(q*(2*(K*(5*(W-1))))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))))
    _ = _ := by ring

section Sequences

variable {P : ℕ → Finset ℂ} {B : ℝ} {L R : ℕ → ℕ}

theorem ready_eventually (hb : Rank.Wild.Drawing.Boards P B)
    (hl : SlowLines P D) (hr : Remote P L R) (hk : 0 < K) (q : ℕ) :
    ∀ᶠ n in atTop, Ready (P n) D K q (L n) (R n) := by
  filter_upwards [hr.grows.eventually (eventually_ge_atTop (4*q*K*5+groupLength D K q)),
    hr.deep.eventually (eventually_ge_atTop (width (control K q)*groupLength D K q)),
    hr.slow 4,hr.rare (4*(2*q)),hb.size.eventually (eventually_ge_atTop (groupLength D K q))]
    with n hm hw hs he hg
  have hp : 0 < groupLength D K q := Nat.succ_pos _
  exact ⟨hl.count n,hk,moderate (by omega) (by omega) hs.le,by omega,hg,hw,he⟩

theorem short_eventually (hb : Rank.Wild.Drawing.Boards P B)
    (hl : SlowLines P D) (hq : 0 < q) :
    ∀ᶠ n in atTop, ∀ E ⊆ (P n).offDiag, Saves (P n) q E (Angles.Short (P n) (2304*q)) := by
  obtain ⟨b,hm,hs⟩ := hl.bound
  filter_upwards [hs 2,hb.size.eventually (eventually_ge_atTop ((18*q)^2))]
    with n hn hg E he
  have h : 18*q*b n ≤ (P n).card := by
    by_cases h' : b n ≤ 18*q
    · rw [sq] at hg
      exact (Nat.mul_le_mul_left _ h').trans hg
    rw [sq] at hn
    exact (Nat.mul_le_mul (by omega) (Nat.le_succ _)).trans hn.le
  apply le_trans _ (rich_charge hq (hm n) h)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro e h'
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h'
  exact mem_filter.mpr ⟨he h₁,le_of_not_gt fun hlt => h₂ ⟨he h₁,hlt⟩⟩

end Sequences

end Directions.BandGap.Lift.TwoObserver.Selection
