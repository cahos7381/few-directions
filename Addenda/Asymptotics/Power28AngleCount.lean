module

public import Addenda.Asymptotics.Power28AnglePanel
public import Addenda.Asymptotics.Power28Frost

/-!
# A finite angular multiplicity estimate with one fixed polynomial resolution
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

open Wiring

variable {P W : Finset ℂ} {B q q₀ t u r s ρ v : ℝ} {a b l A D K k J L U : ℕ}

def passed (P : Finset ℂ) (ρ : ℝ) (A L : ℕ) :=
  kept P ρ 1 L \ closeSet P (radius ρ A P.card)

theorem passed_local (hp : 0 < ρ) (hu : ρ < 1)
    (hA : 0 < A) (hD : loadCost A 0 ≤ D) (P : Finset ℂ) :
    Local P (passed P ρ A L) (radius ρ A P.card) (ρ^D) (waitLevel L) := by
  refine ⟨sdiff_subset.trans (filter_subset _ _),?_,?_⟩
  · intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    have hx' := (mem_filter.mp hx).1
    have he := empty_others hx' hn le_rfl
    unfold others at he
    have hh := card_erase_add_one (s := node P (radius ρ A P.card) x)
      (a := x) (mem_node.mpr ⟨hx',by rw [dist_self]; exact (pow_pos hp _).le⟩)
    rw [he,card_empty] at hh
    have : 0 < waitLevel L := by unfold waitLevel; positivity
    omega
  intro j hw hj x hx
  exact delayed_count hp hu hA hD hj (mem_sdiff.mp hx).1 hw

def angleCost (k l : ℕ) := 12*k*expense l

def angleCut (k l L : ℕ) := (2^(level (angleCost k l) (waitLevel L)+l))^10

theorem angleCost_pos (hk : 0 < k) (l : ℕ) : 0 < angleCost k l := by
  unfold angleCost expense
  positivity

theorem count_remote (hs : Slack P B a q₀) (hreg : Regular P) (hb : 0 < B)
    (hu : 16*q₀ ≤ 1) (hp : 0 < ρ) (hρ : ρ < 1)
    (hrq : ρ^D ≤ q₀) (hq : 0 < q) (hqq : q ≤ q₀)
    (hl : (ρ^D)^(l+1) ≤ q) (hl' : l ≤ Nat.log 2 P.card)
    (hn : 2 ≤ P.card) (hv : v ≤ radius ρ (104*D) P.card)
    (hA : 0 < A) (hD : loadCost A 0 ≤ D) (hk : 0 < k)
    (hs₀ : Sparse P s U) (hs₁ : 0 < s) (hs₂ : s ≤ 1)
    (hs₃ : 32*ρ^(Nat.log 2 P.card)*B^3 ≤ s^4) (hs₄ : ρ^(Nat.log 2 P.card)*B ≤ s)
    (hs₅ : (angleCost k l)^2*U ≤ P.card) :
    3*k*(remote P (passed P ρ A L) q v (angleCut k l L)).card ≤ P.card^2 := by
  let b := angleCost k l
  let W := passed P ρ A L
  let j := level b (waitLevel L)+l
  have hD' : A ≤ D := (show A ≤ 96*A by omega).trans ((le_max_right _ _).trans hD)
  have hW := passed_local (L := L) hp hρ hA hD P
  obtain ⟨i,hi,T,h,he⟩ := paid_panel hs hreg hb hu hp hρ hrq hq hqq hl hl' hn hv W
    (angleCut k l L)
  have hh := range_cost hp hρ hA hD' hi hb hs₃ hs₄
  have hi' := (size_of_log hn).2.1.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hi))
  have hb' : 0 < b := angleCost_pos hk l
  have hlev : 4*stripCharge*b+2*b+waitLevel L ≤ 2^j :=
    (level_cost b (waitLevel L)).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hjq : (ρ^D)^(j+1) ≤ q :=
    (pow_le_pow_of_le_one (pow_pos hp D).le (pow_le_one₀ hp.le hρ.le)
      (show l+1 ≤ j+1 by unfold j; omega)).trans hl
  have h₀ := h.rich_cut hW hs₀ hs₁ hs₂ hh.1 hh.2.1 hs₅ hh.2.2 hi' hb' hlev hjq
  change angleCost k l*(front P (heavy P T q (tooth (ρ^D) (i+1)) (angleCut k l L))
    W q (tooth (ρ^D) (i+1))).card ≤ _ at h₀
  unfold angleCost at h₀
  change 3*k*(remote P W q v (angleCut k l L)).card ≤ _
  linarith only [Nat.mul_le_mul_left (12*k) he,h₀]

theorem count_busy (h₁ : 3*k*(P \ W).card ≤ P.card)
    (h₂ : Sparse P q (P.card/(3*k)))
    (h₃ : 3*k*(remote P W q v K).card ≤ P.card^2) :
    k*(busy P v K).card ≤ P.card^2 := by
  have h₄ : 3*k*(short P q).card ≤ P.card^2 := by
    linarith only [Nat.mul_le_mul_left (3*k) h₂.short,
      Nat.mul_le_mul_left P.card (Nat.mul_div_le P.card (3*k))]
  linarith only [h₃,h₄,Nat.mul_le_mul_right P.card h₁,
    Nat.mul_le_mul_left (3*k) (busy_cost P W q v K)]

end Directions.BandGap.Escape28.Power28

