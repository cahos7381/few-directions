module

public import Addenda.Asymptotics.Power28Choose

/-!
# One initial supply and one reusable passage between polynomial scales
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

open Wiring

variable {P T : Finset ℂ} {B q t s ρ : ℝ} {a b A D L i n J U : ℕ}

theorem initial (hs : Slack P B a q) (hreg : Regular P) (hb : 0 < B)
    (hu : 16*q ≤ 1) (hp : 0 < ρ) (hρ : ρ < 1)
    (hrq : ρ^D ≤ q) (hn : 2 ≤ P.card) :
    ∃ t, radius ρ (newCost a D) P.card ≤ t^2 ∧ P.card < a*(weak P t a).card := by
  obtain ⟨i,_,T,h,hm,hr⟩ := panel_selection hs hreg hb hu hp hρ hrq hn
  exact ⟨_,hr,supply h.strips.size hs h.sub h.sep
    (by linarith only [hm,Nat.zero_le P.card])⟩

theorem range_cost (hp : 0 < ρ) (hρ : ρ < 1) (hA : 0 < A) (hD : A ≤ D)
    (hi : Nat.log 2 n ≤ i) (hB : 0 < B)
    (hs : 32*ρ^(Nat.log 2 n)*B^3 ≤ s^4) (hs' : ρ^(Nat.log 2 n)*B ≤ s) :
    let t := tooth (ρ^D) (i+1)
    let u := radius ρ A n
    32*t*B^3 ≤ u*s^4 ∧ dilate t (ρ^D) i*B ≤ s ∧ (ρ^D)^(i+1) ≤ u := by
  let z := (ρ^D)^(i+1)
  have hz : 0 < z := by unfold z; positivity
  have hq : z ≤ radius ρ A n := by
    unfold z radius
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hp.le hρ.le (Nat.mul_le_mul hD (hi.trans (Nat.le_succ _)))
  have h₁ : radius ρ A n ≤ ρ^(Nat.log 2 n) :=
    pow_le_pow_of_le_one hp.le hρ.le (Nat.le_mul_of_pos_left _ hA)
  have hz' : z ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ hp.le hρ.le)
  have ht : tooth (ρ^D) (i+1) ≤ z^4 := by
    unfold tooth z
    rw [← pow_mul (ρ^D) (i+1) 4]
    exact pow_le_pow_of_le_one (by positivity) (pow_le_one₀ hp.le hρ.le) (by omega)
  refine ⟨?_,?_,hq⟩
  · have h₂ : tooth (ρ^D) (i+1) ≤ radius ρ A n * ρ^(Nat.log 2 n) := by
      apply (ht.trans (pow_le_pow_of_le_one hz.le hz' (show 2 ≤ 4 by decide))).trans
      rw [sq]
      exact mul_le_mul hq (hq.trans h₁) hz.le (hz.le.trans hq)
    linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ B^3 by positivity),
      mul_le_mul_of_nonneg_left hs (hz.le.trans hq)]
  · have h₂ : dilate (tooth (ρ^D) (i+1)) (ρ^D) i ≤ z^2 := by
      change tooth (ρ^D) (i+1)/z^2 ≤ z^2
      rw [div_le_iff₀ (by positivity)]
      exact ht.trans_eq (by ring)
    have h₃ : z^2 ≤ z := by nlinarith
    exact (mul_le_mul_of_nonneg_right (h₂.trans (h₃.trans (hq.trans h₁))) hB.le).trans hs'

theorem advance (hs : Slack P B a q) (hreg : Regular P) (hb : 0 < B)
    (hu : 16*q ≤ 1) (hp : 0 < ρ) (hρ : ρ < 1)
    (hrq : ρ^D ≤ q) (hn : 2 ≤ P.card)
    (hA : 0 < A) (hd : loadCost A 0 ≤ D)
    (hs₀ : Sparse P s U) (hs₁ : 0 < s) (hs₂ : s ≤ 1)
    (hs₃ : 32*ρ^(Nat.log 2 P.card)*B^3 ≤ s^4) (hs₄ : ρ^(Nat.log 2 P.card)*B ≤ s)
    (hs₅ : b^2*U ≤ P.card) (hb' : 0 < b)
    (ht : radius ρ A P.card ≤ t^2) (J L : ℕ) :
    ∃ t' T, Size q t' ∧ T ⊆ codes P ∧
      radius ρ (newCost a D) P.card ≤ t'^2 ∧
      8*a*(missing P T t').card ≤ P.card ∧
      b*(front P (heavy P T q t' (cutoff b (J+waitLevel L))) (kept P ρ 1 L ∩ weak P t J) q t').card
        ≤ 4*P.card^2 := by
  obtain ⟨i,hi,T,h,hm,hr⟩ := panel_selection hs hreg hb hu hp hρ hrq hn
  have hD : A ≤ D := (show A ≤ 96*A by omega).trans ((le_max_right _ _).trans hd)
  have hW := local_kept hp hρ hA hd ht 1 J L
  have hh := range_cost hp hρ hA hD hi hb hs₃ hs₄
  have hi' := (size_of_log hn).2.1.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hi))
  exact ⟨_,T,h.strips.size,h.sub,hr,hm,h.rich hW hs₀ hs₁ hs₂ hh.1 hh.2.1 hs₅ hh.2.2 hi' hb' hrq⟩

end Directions.BandGap.Escape28.Power28

