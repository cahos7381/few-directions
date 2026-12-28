module

public import Directions.Occupancy.SweepLight

/-!
# Heavy equal heights and the weighted incidence bound
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sweep

open scoped Classical

variable {α : Type*} {E F : Finset α} {w : α → ℕ} {e f : α}
    {n k b i j t u m : ℕ}

namespace Frame

variable (a : Frame E)

variable {a} {T : α → Finset ℕ} {A : Finset ℕ} {d r : α → ℕ} {R : ℕ}

def overlap (a : Frame E) (T : α → Finset ℕ) (e : α) :=
  E.filter fun f => 5 ≤ ((T e).filter fun t => a.h f t = a.y t).card

def LightOverlap (a : Frame E) (T : α → Finset ℕ) (k : ℕ) : Prop :=
  ∀ e ∈ E, 2*(∑ f ∈ a.overlap T e, a.w f) ≤ k

theorem heavy_one (h : a.LightOverlap T k) (he : e ∈ E)
    (hA : A ⊆ T e) (hm : ∀ t ∈ A, k < a.depth t) : k*A.card ≤ 8*a.mass := by
  have hl : k*A.card ≤ ∑ t ∈ A, a.depth t := by
    rw [mul_comm,←smul_eq_mul,←sum_const]
    exact sum_le_sum fun t ht => (hm t ht).le
  have hb (f) (hf : f ∈ E) :
      (∑ t ∈ A, if a.h f t = a.y t then a.w f else 0) ≤
        4*a.w f + A.card*(if f ∈ a.overlap T e then a.w f else 0) := by
    rw [←sum_filter,sum_const,smul_eq_mul]
    split_ifs with h₁
    · exact le_trans (Nat.mul_le_mul_right _ (card_filter_le ..)) (Nat.le_add_left ..)
    have h₂ : ((T e).filter fun t => a.h f t = a.y t).card < 5 :=
      lt_of_not_ge fun hg => h₁ (mem_filter.mpr ⟨hf,hg⟩)
    exact le_trans (Nat.mul_le_mul_right _ ((card_le_card (filter_subset_filter _ hA)).trans
      (show ((T e).filter fun t => a.h f t = a.y t).card ≤ 4 by omega))) (Nat.le_add_right ..)
  unfold depth at hl
  rw [sum_comm] at hl
  have hu := hl.trans (sum_le_sum hb)
  have ht : E.filter (· ∈ a.overlap T e) = a.overlap T e := by
    ext f
    simp [overlap]
  rw [sum_add_distrib,←mul_sum,←mul_sum,←sum_filter,ht] at hu
  unfold mass
  linarith only [hu,Nat.mul_le_mul_left A.card (h e he)]

theorem Readings.heavy (h : a.Readings T d r n) (hh : a.LightOverlap T k) :
    k*(∑ e ∈ E, d e * ((T e).filter (fun t => ¬a.depth t ≤ k)).card) ≤ 8*a.mass^2 := by
  rw [mul_sum,show 8*a.mass^2 = a.mass*(8*a.mass) by ring]
  conv_rhs => lhs;rw [mass]
  rw [sum_mul]
  apply sum_le_sum
  intro e he
  rw [mul_left_comm]
  exact Nat.mul_le_mul (h.size _ he) (heavy_one hh he (filter_subset ..)
    (fun t ht => lt_of_not_ge (mem_filter.mp ht).2))

/-- A sweep with two degrees of control. The threshold for a large tie
is R^5, and the fifth moment uses five distinct observations. -/
theorem incidence (h : a.Readings T d r n) (hs : a.Stable n m) (hr : 0 < R)
    (hh : a.LightOverlap T (R^5)) :
    R^5 * (∑ e ∈ E, d e * (T e).card) ≤
      37*n*R^9 + (80*m+48)*a.mass^2 + 80*R^10 := by
  have ha (e) (_ : e ∈ E) :
      d e * (T e).card = d e * ((T e).filter (fun t => a.depth t ≤ R^5)).card +
        d e * ((T e).filter (fun t => ¬a.depth t ≤ R^5)).card := by
    rw [←mul_add,card_filter_add_card_filter_not]
  rw [sum_congr rfl ha,sum_add_distrib]
  have hv : R^5*a.mass ≤ R^10+a.mass^2 := by
    rcases le_total (R^5) a.mass with he|he
    · exact le_trans (by rw [pow_two];exact Nat.mul_le_mul_right _ he) (Nat.le_add_left ..)
    exact le_trans (by rw [show R^10 = R^5*R^5 by ring]; exact Nat.mul_le_mul_left _ he)
      (Nat.le_add_right ..)
  linarith only [hv,h.heavy hh,Nat.mul_le_mul_left (R^5) (h.light hr),a.count hs (R^5)]

end Frame

end Sweep

end Directions
