module

public import Directions.Occupancy.STIncidence

/-!
# The sum of degrees of rich lines
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace ST

variable {P L : Finset ℂ} {p q l m : ℂ} {t k : ℕ}

def degree (P : Finset ℂ) (l : ℂ) := (P.filter (Hit l)).card

theorem line_unique (hp : Hit l p) (hq : Hit l q) (hm : Hit m p) (hn : Hit m q)
    (hd : p ≠ q) : l = m := by
  have ht : p.re ≠ q.re := fun h => hd (hit_ext hp hq h)
  refine slope_ext hp hm (mul_right_cancel₀ (sub_ne_zero.mpr ht) ?_)
  unfold Hit val at hp hq hm hn
  linarith

theorem secants (h : ∀ l ∈ L, ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ Hit l p ∧ Hit l q) :
    L.card ≤ P.card^2 := by
  choose! p hp using h
  choose! q hq using fun l hl => (hp l hl).2
  have hs : L.card ≤ (P ×ˢ P).card := by
    apply card_le_card_of_injOn (fun l => (p l,q l))
    · exact fun l hl => mem_product.mpr ⟨(hp l hl).1,(hq l hl).1⟩
    intro l hl m hm he
    obtain ⟨_,hd,ha,hb⟩ := hq l hl
    obtain ⟨_,_,hc,hd'⟩ := hq m hm
    simp only [Prod.mk.injEq] at he
    rw [←he.1] at hc
    rw [←he.2] at hd'
    exact line_unique ha hb hc hd' hd
  rwa [card_product,← pow_two] at hs

theorem rich_aux (hk : 0 < k) (ht : 6*k ≤ t) (hu : t ≤ 12*k)
    (hm : ∀ l ∈ L, t ≤ degree P l) :
    t^2 * inc P L ≤ 2*t^2 * P.card + 288*P.card^2 := by
  have hl : 6*k*L.card ≤ inc P L := by
    rw [sum_lines]
    apply le_trans (b := ∑ _ ∈ L, 6*k)
    · simp [mul_comm]
    exact sum_le_sum (fun l h => ht.trans (hm _ h))
  have h := incidence_dual P L hk
  have h₁ : k^2*inc P L ≤ 2*P.card^2 + 2*k^2*P.card := by
    have h₂ := Nat.mul_le_mul_left (k^2) hl
    rw [show k^2*(6*k*L.card) = 6*k^3*L.card by ring] at h₂
    linarith
  have h₂ := Nat.pow_le_pow_left hu 2
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < k^2)
  calc
    _ = t^2*(k^2*inc P L) := by ring
    _ ≤ t^2*(2*P.card^2+2*k^2*P.card) := Nat.mul_le_mul_left _ h₁
    _ = t^2*(2*P.card^2)+t^2*(2*k^2*P.card) := by ring
    _ ≤ (12*k)^2*(2*P.card^2)+t^2*(2*k^2*P.card) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ h₂) _
    _ = _ := by ring

theorem rich (ht : 0 < t)
    (hs : ∀ l ∈ L, ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ Hit l p ∧ Hit l q)
    (hm : ∀ l ∈ L, t ≤ degree P l) :
    t^2 * inc P L ≤ 2*t^2*P.card + 288*P.card^2 := by
  by_cases hk : 6 ≤ t
  · exact rich_aux (k := t/6) (by omega) (by omega) (by omega) hm
  have h : inc P L ≤ P.card+4*P.card^2 := by
    have h := incidence_dual P L (show 0<1 by decide)
    norm_num at h
    have := secants hs
    omega
  have h' : t^2 ≤ 25 := Nat.pow_le_pow_left (show t ≤ 5 by omega) 2
  have hp := Nat.mul_le_mul_right (4*P.card^2) h'
  have hq := Nat.mul_le_mul_left (t^2) h
  nlinarith

end ST

end Directions
