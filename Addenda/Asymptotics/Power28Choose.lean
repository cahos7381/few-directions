module

public import Addenda.Asymptotics.Power28Local

/-!
# A polynomial range of scales supporting the finite panel hypotheses
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

open Wiring

variable {P T : Finset ℂ} {B q t ρ r s : ℝ} {a A D L i j w n : ℕ}

def lengthCost (a : ℕ) := 2 + (4*(16*a))^2*3

def newCost (a D : ℕ) := D*(8*lengthCost a)

theorem cost_pos (a : ℕ) (hD : 0 < D) : 0 < newCost a D := by
  unfold newCost lengthCost
  positivity

theorem size_of_log (hn : 2 ≤ n) : 0 < Nat.log 2 n ∧
    n < 2^(Nat.log 2 n+1) ∧ 2*n ≤ 2^(3*Nat.log 2 n) := by
  have hw : 1 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  have hm := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  refine ⟨hw,hm,(Nat.mul_le_mul_left 2 hm.le).trans ?_⟩
  rw [mul_comm,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem fine_size (hr : 0 < r) (hu : 16*r ≤ 1) (hj : j ≤ i+1) :
    Size (r^(j+1)) (tooth r (i+1)) ∧ tooth r (i+1) ≤ (r^(j+1))^4 := by
  have h₁ : r^(j+1) ≤ r := by
    have hh := pow_le_pow_of_le_one hr.le (by linarith : r ≤ 1)
      (show 1 ≤ j+1 by omega)
    rwa [pow_one] at hh
  have h₂ : tooth r (i+1) ≤ (r^(j+1))^4 := by
    rw [tooth,← pow_mul]
    exact pow_le_pow_of_le_one hr.le (by linarith) (by omega)
  have h₃ := h₂.trans (pow_le_pow_of_le_one (by positivity)
    (by linarith : r^(j+1) ≤ 1) (by decide : 2 ≤ 4))
  exact ⟨⟨by positivity,by linarith,pow_pos hr _,by nlinarith [pow_pos hr (j+1)],h₃⟩,h₂⟩

theorem tooth_range (hp : 0 < ρ) (hu : ρ < 1) (hw : 0 < w)
    (hi : i ∈ Ico w (w+(4*(16*a))*(4*(16*a)*(3*w)))) (D : ℕ) :
    ρ^(newCost a D*w) ≤ (tooth (ρ^D) (i+1))^2 := by
  rw [tooth,← pow_mul,← pow_mul]
  apply pow_le_pow_of_le_one hp.le hu.le
  have hh : i+1+1 ≤ lengthCost a*w := by
    unfold lengthCost
    linarith only [(mem_Ico.mp hi).2,hw]
  unfold newCost
  linarith only [Nat.mul_le_mul_left D hh]

theorem panel_selection (hs : Slack P B a q) (hreg : Regular P) (hb : 0 < B)
    (hu : 16*q ≤ 1) (hp : 0 < ρ) (hρ : ρ < 1)
    (hrq : ρ^D ≤ q) (hn : 2 ≤ P.card) :
    ∃ i ≥ Nat.log 2 P.card, ∃ T,
      let t := tooth (ρ^D) (i+1)
      Panel P T B q t (ρ^D) i ∧ 8*a*(missing P T t).card ≤ P.card ∧
      radius ρ (newCost a D) P.card ≤ t^2 := by
  let w := Nat.log 2 P.card
  obtain ⟨hw,_,hN⟩ := size_of_log hn
  have ha : 0 < a := by have := hs.two; omega
  have hd : 0 < ρ^D := pow_pos hp _
  have hD := hs.cap.trans hN
  have hr : 16*ρ^D ≤ 1 := by linarith
  obtain ⟨i,hi,T,hT,hsz,hsep,hg,hm⟩ := quiet_pack (codes P) hd hrq hu
    (show 0 < 16*a by positivity) (show 0 < 3*w by positivity) hD w
  refine ⟨i,(mem_Ico.mp hi).1,T,?_,?_,?_⟩
  · have ht : tooth (ρ^D) (i+1) ≤ q^4 := by
      have hh := (fine_size hd hr (show 0 ≤ i+1 by omega)).2
      simp only [zero_add,pow_one] at hh
      exact hh.trans (pow_le_pow_left₀ hd.le hrq _)
    refine ⟨make_strips hs hreg hb hsz ht,hs.cap,hT,hsep,hg,hd,by linarith,?_⟩
    intro j hj
    have hr' := (fine_size hd hr (hj.trans (Nat.le_succ _)))
    have hsmall : (ρ^D)^(j+1) ≤ q := by
      have hh := pow_le_pow_of_le_one hd.le (by linarith : ρ^D ≤ 1)
        (show 1 ≤ j+1 by omega)
      rw [pow_one] at hh
      exact hh.trans hrq
    exact make_strips (hs.mono hb (by positivity) hsmall) hreg hb hr'.1 hr'.2
  · unfold missing
    linarith only [hm,hs.cap]
  · exact tooth_range hp hρ hw hi D

end Directions.BandGap.Escape28.Power28

