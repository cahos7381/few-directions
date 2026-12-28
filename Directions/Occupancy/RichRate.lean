module

public import Directions.Occupancy.RichSummation

/-!
# Applying the trace estimate at one threshold
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

variable {I : Finset ℕ} {R : ℕ → Finset Key} {q n h k j i L H T U : ℕ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {l : ℂ}


variable {D : Finset ℝ} {P S O X Y Z : Finset ℂ} {z u : Coeff}
    {B : ℕ → Finset ℂ} {Q : ℕ × ℂ → Coeff} {A : ℕ × ℂ → Finset ℂ}
    {a : Scene S P D} {b : Table I R n q}
    {V p' r s w m c d J K M N W j' s' v x y t g α β γ μ : ℕ}

namespace Rich


open Scene Scene.Pull Table
variable {G : ℕ × ℂ → Finset ℂ}

def top (b : Table I R n q) (E : Finset (ℕ × ℂ)) (J k : ℕ) :=
  E.filter fun e => k^5*J ≤ b.hits e

def bill (b : Table I R n q) (E : Finset (ℕ × ℂ)) (J k : ℕ) :=
  ∑ e ∈ top b E J k, b.mult e*b.hits e

variable (p : Scene.Pull a b E O Q A H)
include p

variable (sz : Estimate s α β c) (hs : Scale s α β c O.card q I.card H J)
include sz hs

theorem rate_one (hk : 0<k) (hv : k≤V) (hu : V^5*J ≤ 32*q) (hq : k^5*J ≤ q) :
    let x := ∑ e ∈ top b E J k, b.mult e
    k*(k^5*J*x) ≤ 10000*J*I.card^2 ∨ V*(k^5*J*x) ≤ 4*k*(10000*J*I.card^2) := by
  have hr := hs.large
  have hj := hs.min
  have ht : J ≤ k^5*J := Nat.le_mul_of_pos_left _ (pow_pos hk _)
  have hF : top b E J k ⊆ E := filter_subset ..
  have hn : ∀ e ∈ top b E J k, 10 ≤ b.hits e := fun _ h =>
    (hj.trans (hr.trans ht)).trans (mem_filter.mp h).2
  obtain ⟨G,g⟩ := build p hF hn
  have hm := norm p hF g hs.cap
  have hx (X) (h : X ∈ (top b E J k).image G) : trace O X ∧ k^5*J ≤ 2*X.card := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    have h := g.piece e he
    exact ⟨h.kind,(((mem_filter.mp he).2.trans (p.cover e (hF he))).trans h.large).trans
      (Nat.mul_le_mul_left 2 (card_le_card inter_subset_right))⟩
  have hz := sz O _ _ (a.sep.mono (coe_subset.mpr p.set)) (hr.trans ht)
    ((Nat.pow_le_pow_left hq 2).trans hs.high) hx
  rcases hz with h|h
  · exact Or.inl (main_rate hk (by omega) hm (absorption hs.pow hs.exp (by omega) ht (h.trans hs.main)))
  exact Or.inr (other_rate hv hu hm h hs.rest)


theorem layers : bill b E J 1 ≤ 320*(10000*J*I.card^2) := by
  obtain ⟨V,hv,hq,hu⟩ := endpoint q (by have := hs.large;have := hs.min;omega : 0<J)
  apply sum_layers hv
  · intro k hk
    have he : top b E J k = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨he,hl⟩ := mem_filter.mp he
      exact hq.not_ge (((Nat.mul_le_mul_right J (Nat.pow_le_pow_left hk 5)).trans hl).trans
        (b.event_bounded (p.events he)))
    rw [bill,he,sum_empty]
  intro k hk hk'
  by_cases hn : k^5*J ≤ q
  · have hj : J≤q := (Nat.le_mul_of_pos_left _ (pow_pos hk 5)).trans hn
    have hl := rate_one p sz hs hk hk'.le (hu hj) hn
    apply cost_split hl
    have hsub : top b E J (2*k) ⊆ top b E J k := by
      intro e he
      obtain ⟨he,hx⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨he,(Nat.mul_le_mul_right J (Nat.pow_le_pow_left (by omega) _)).trans hx⟩
    unfold bill
    rw [←sum_sdiff hsub,add_comm]
    apply Nat.add_le_add_left
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset (show top b E J k \ top b E J (2*k) ⊆ top b E J k from sdiff_subset))
    apply sum_le_sum
    intro e he
    obtain ⟨he,hx⟩ := mem_sdiff.mp he
    have hb : b.hits e < (2*k)^5*J := lt_of_not_ge (fun h =>
      hx (mem_filter.mpr ⟨(mem_filter.mp he).1,h⟩))
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ hb.le
  have he : top b E J k = ∅ := eq_empty_of_forall_notMem fun _ h =>
    hn ((mem_filter.mp h).2.trans (b.event_bounded (p.events (mem_filter.mp h).1)))
  rw [bill,he,sum_empty,mul_zero]
  exact Nat.zero_le _

end Rich

end Views

end Directions
