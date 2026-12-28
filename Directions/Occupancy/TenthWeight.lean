module

public import Directions.Occupancy.TenthEvents

/-!
# The five-thirds moment of line multiplicities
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

theorem cost_exists (d : ℕ) : ∃ p : ℕ, d^5 ≤ p^3 := by
  refine ⟨d^2,?_⟩
  rw [←pow_mul]
  by_cases h : d = 0
  · simp [h]
  exact Nat.pow_le_pow_right (by omega) (by decide)

def charge (d : ℕ) := Nat.find (cost_exists d)

theorem charge_spec (d : ℕ) : d^5 ≤ (charge d)^3 := Nat.find_spec (cost_exists d)

theorem charge_ge (d : ℕ) : d ≤ charge d := by
  by_cases h : d = 0
  · omega
  by_contra! he
  exact (Nat.pow_lt_pow_left he (by decide : 3 ≠ 0)).not_ge
    ((Nat.pow_le_pow_right (by omega : 0 < d) (by decide : 3 ≤ 5)).trans (charge_spec d))

theorem charge_pow {d x : ℕ} (hd : d ≤ x^3) : charge d ≤ x^5 :=
  Nat.find_min' _ ((Nat.pow_le_pow_left hd 5).trans (by rw [pow_right_comm]))

theorem charge_small (d : ℕ) : charge d ≤ d^2 := by
  apply Nat.find_min'
  rw [←pow_mul]
  by_cases h : d = 0
  · simp [h]
  exact Nat.pow_le_pow_right (by omega) (by decide)

namespace Table

variable (a : Table I R n q)

def tail (H T : ℕ) := (a.events H).filter (fun e => T ≤ a.mult e)

theorem moment_aux (hh : H^2 ≤ I.card) (m : ℕ) (hm : H ≤ m+T) (ht : 0 < T) :
    T * (∑ e ∈ a.tail H (T^3), charge (a.mult e)) ≤ 18560*I.card^2 := by
  induction m generalizing T with
  | zero =>
    have h : a.tail H (T^3) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨he,hg⟩ := mem_filter.mp he
      have := (a.event.mp he).2.2.2.2
      have := Nat.le_self_pow (by decide : 3 ≠ 0) T
      omega
    simp [h]
  | succ m ih =>
    by_cases hx : H ≤ T^3
    · have h : a.tail H (T^3) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro e he
        obtain ⟨he,hg⟩ := mem_filter.mp he
        exact (a.event.mp he).2.2.2.2.not_ge (hx.trans hg)
      simp [h]
    have h₁ := ih (T := 2*T) (by omega) (by omega)
    have h₂ := a.events_tail (pow_pos ht 3) ((Nat.pow_le_pow_left (le_of_not_ge hx) 2).trans hh) H
    let A := a.tail H (T^3)
    let B := a.tail H ((2*T)^3)
    have hs : B ⊆ A := by
      intro e he
      obtain ⟨he,hu⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨he,(Nat.pow_le_pow_left (by omega : T ≤ 2*T) 3).trans hu⟩
    have hb (e) (he : e ∈ A \ B) : charge (a.mult e) ≤ (2*T)^5 := by
      obtain ⟨he,hb⟩ := mem_sdiff.mp he
      exact charge_pow (le_of_not_gt fun h => hb (mem_filter.mpr ⟨(mem_filter.mp he).1,h.le⟩))
    have h₃ := (sum_le_card_nsmul _ _ _ hb).trans
      (show (A \ B).card • ((2*T)^5) ≤ A.card*((2*T)^5) by
        rw [smul_eq_mul];exact Nat.mul_le_mul_right _ (card_le_card sdiff_subset))
    change (T^3)^2*A.card ≤ _ at h₂
    have h₄ := sum_sdiff hs (f := fun e => charge (a.mult e))
    change T * (∑ e ∈ A, charge (a.mult e)) ≤ _
    change 2*T * (∑ e ∈ B, charge (a.mult e)) ≤ _ at h₁
    linarith only [h₁,h₂,Nat.mul_le_mul_left T h₃,congrArg (T*·) h₄]

theorem moment (hh : H^2 ≤ I.card) :
    ∑ e ∈ a.events H, charge (a.mult e) ≤ 18560*I.card^2 := by
  have ht : a.tail H (1^3) = a.events H :=
    filter_true_of_mem (fun _ he => (a.event.mp he).2.2.2.1)
  simpa only [ht,one_mul] using a.moment_aux hh H (T := 1) (by omega) (by decide)

end Table

end Views

end Directions
