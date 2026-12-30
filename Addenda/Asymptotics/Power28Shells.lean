module

public import Addenda.Asymptotics.Power28Pairs

/-!
# Combining all smaller distance shells inside a quota interval
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

variable {P T W : Finset ℂ} {Z : ℂ → ℂ} {B q t u r s : ℝ} {J i j l : ℕ} {k : ℤ}

structure Local (P W : Finset ℂ) (u r : ℝ) (J : ℕ) : Prop where
  sub : W ⊆ P
  weak : ∀ x ∈ W, (node P u x).card ≤ J
  scale : ∀ j : ℕ, J ≤ 2^j → u < r^(j+1) → ∀ x ∈ W,
    (2^j)^16*(others P (r^(j+1)) x).card ≤ P.card

theorem Local.shell (h : Local P W u r J) (hJ : J ≤ 2^j) (hj : u < r^(j+1)) (hs : 0 < s) :
    (2^j)^16*(annulus W s (r^(j+1))).card ≤ P.card^2 := by
  have he : (annulus W s (r^(j+1))).card =
      ∑ x ∈ W, (W.filter fun y => s < dist x y ∧ dist x y ≤ r^(j+1)).card := by
    simp_rw [annulus,count_one,sum_product]
  rw [he,mul_sum]
  apply le_trans (b := W.card*P.card) _ (by rw [sq]; exact Nat.mul_le_mul_right _ (card_le_card h.sub))
  rw [← smul_eq_mul]
  apply sum_le_card_nsmul
  intro x hx
  apply le_trans _ (h.scale j hJ hj x hx)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro y hy
  obtain ⟨hy,hd,he⟩ := mem_filter.mp hy
  exact mem_erase.mpr ⟨(dist_pos.mp (hs.trans hd)).symm,mem_node.mpr ⟨h.sub hy,he⟩⟩

theorem Roll.accum {j : ℕ} (h : Roll P T Z B q t r i) (hj : j ≤ i) (hjq : r^(j+1) ≤ q) (hi : r^(i+1) ≤ u)
    (hs : Scale P T q t (2^l)) (hW : Local P W u r J) (hJ : J ≤ 2^j) (k : ℤ) :
    (2^j)^15*(∑ v ∈ cells P T Z B q t k, (inside W (cell P Z B t v) u (r^(j+1))).card)
      ≤ 8192*P.card^2 := by
  rcases le_or_gt (r^(j+1)) u with hz|hz
  · have hem (X) : inside W X u (r^(j+1)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have hd := (mem_filter.mp (mem_filter.mp he).1).2
      exact hd.1.not_ge (hd.2.trans hz)
    simp [hem]
  have hj' : j+1 ≤ i := by
    by_contra hn
    have he : j=i := by omega
    exact hz.not_ge (he.symm ▸ hi)
  have hJ' : J ≤ 2^(j+1) := hJ.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have ih := h.accum hj' (h.advance hjq) hi hs hW hJ' k
  let F := fun x y =>
    ∑ v ∈ cells P T Z B q t k, (inside W (cell P Z B t v) x y).card
  have hadd : F u (r^(j+1)) ≤ F u (r^(j+1+1)) + F (r^(j+1+1)) (r^(j+1)) := by
    unfold F
    rw [← sum_add_distrib]
    apply sum_le_sum
    exact fun _ _ => inside_split ..
  have hh := h.shell hj' (h.advance hjq) hs W k (r^(j+1))
  have hp := hW.shell hJ hz (pow_pos h.pos (j+1+1))
  have hnew : (2^j)^15 * F (r^(j+1+1)) (r^(j+1)) ≤ 4096*P.card^2 := by
    change F (r^(j+1+1)) (r^(j+1)) ≤ _ at hh
    rw [pow_succ 2 (j+1),pow_succ 2 j] at hh
    linarith only [Nat.mul_le_mul_left ((2^j)^15) hh,hp]
  change (2^(j+1))^15 * F u (r^(j+1+1)) ≤ _ at ih
  have hold : (2^j)^15 * F u (r^(j+1+1)) ≤ 4096*P.card^2 := by
    rw [pow_succ 2 j,mul_pow] at ih
    linarith only [ih,Nat.zero_le (P.card^2)]
  change (2^j)^15 * F u (r^(j+1)) ≤ _
  linarith only [hnew,hold,Nat.mul_le_mul_left ((2^j)^15) hadd]
termination_by i-j
decreasing_by omega

def stripCharge : ℕ := 2048*squareCost + 4096*8192

theorem Roll.joins (h : Roll P T Z B q t r i) (hj : j ≤ i) (hjq : r^(j+1) ≤ q)
    (hr : 2 ≤ 2^j) (hJ : J ≤ 2^j) (hn : (2^j)^16 ≤ P.card) (hi : r^(i+1) ≤ u)
    (hs : Scale P T q t (2^j)) (hW : Local P W u r J) (k : ℤ) :
    2^j*(Escape28.joins P T W Z B q t k).card ≤ stripCharge*P.card^2 := by
  let X := cell P Z B t
  let V := cells P T Z B q t k
  let m := fun v => (X v).card
  let e := fun v => (inside W (X v) u (r^(j+1))).card
  choose F hf he using fun v => reps_with_cost hW.sub hW.weak (X v) (pow_pos h.pos (j+1))
  have ch := h.charge hj hjq hr hJ hn hs hf k
  have cs := h.accum hj hjq hi hs hW hJ k
  have hcost : (Escape28.joins P T W Z B q t k).card ≤
      (∑ v ∈ V, m v*(J*(F v).card)) + 4096*(2^j)^10*∑ v ∈ V, e v := by
    rw [mul_sum,← sum_add_distrib]
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro v hv
    have hm : m v ≤ 4096*(2^j)^10 := by
      change (cell P Z B t v).card ≤ _
      linarith only [h.capacity _ hv,(hs _ (cells_iff.mp hv).1).2]
    rw [card_product,mul_comm]
    change m v*(W ∩ X v).card ≤ _
    exact (Nat.mul_le_mul_left _ (he v)).trans (by
      rw [mul_add]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right (e v) hm) _)
  have hpow : (2^j)^11 ≤ (2^j)^15 := Nat.pow_le_pow_right (by positivity) (by decide)
  change (2^j)^15 * (∑ v ∈ V, e v) ≤ _ at cs
  have hc := (Nat.mul_le_mul_right (∑ v ∈ V, e v) hpow).trans cs
  change 2^j*(∑ v ∈ V, m v*(J*(F v).card)) ≤ _ at ch
  unfold stripCharge
  linarith only [ch,hc,Nat.mul_le_mul_left (2^j) hcost]

theorem Roll.front (h : Roll P T Z B q t r i) (hj : j ≤ i) (hjq : r^(j+1) ≤ q)
    (hr : 2 ≤ 2^j) (hJ : J ≤ 2^j) (hn : (2^j)^16 ≤ P.card) (hi : r^(i+1) ≤ u)
    (hs : Scale P T q t (2^j)) (hW : Local P W u r J) :
    2^j*(Escape28.front P T W q t).card ≤ 2*stripCharge*P.card^2 := by
  have he := (card_le_card (front_sub h.strips h.rays W)).trans (card_union_le ..)
  linarith only [Nat.mul_le_mul_left (2^j) he,h.joins hj hjq hr hJ hn hi hs hW 0,
    h.joins hj hjq hr hJ hn hi hs hW 1]

end Directions.BandGap.Escape28.Power28

