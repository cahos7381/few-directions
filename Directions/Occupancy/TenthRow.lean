module

public import Directions.Occupancy.TenthWeight

/-!
# Controlling one row before the projection to conics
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

namespace Table

variable (a : Table I R n q)

theorem fiber_count (h : F ⊆ a.events H) (i : ℕ) :
    (fiber F i).card ≤ I.card := by
  have hh (e) (he : e ∈ fiber F i) : ∃ j ∈ I, j ≠ i ∧ ST.Hit e.2 (a.pos j) := by
    obtain ⟨he,ht⟩ := mem_filter.mp he
    rw [←ht]
    exact a.row_others (h he)
  choose! j hj hn hx using hh
  apply card_le_card_of_injOn j (fun e he => hj e he)
  have hs := filter_subset_filter (fun e : ℕ × ℂ => e.1 = i) h
  intro e he f hf hh
  exact a.row_fixed (hs he) (hs hf) (hj e he) (hn e he) (hx e he) (hh.symm ▸ hx f hf)

theorem fiber_sum (h : F ⊆ a.events H) (i : ℕ) :
    (∑ e ∈ fiber F i, a.mult e) ≤ 2*I.card := by
  have hf (e) (_ : e ∈ fiber F i) : a.mult e =
      ∑ j ∈ I, if ST.Hit e.2 (a.pos j) then 1 else 0 := by
    rw [mult,a.degree,←sum_filter,sum_const,smul_eq_mul,mul_one]
  rw [sum_congr rfl hf,sum_comm]
  have hh (j) (hj : j ∈ I) : (∑ e ∈ fiber F i, if ST.Hit e.2 (a.pos j) then 1 else 0) ≤
      1 + (if j=i then I.card else 0) := by
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
    split_ifs with hn
    · exact ((card_filter_le ..).trans (a.fiber_count h i)).trans (Nat.le_add_left ..)
    rw [add_zero]
    apply card_le_one.mpr
    intro e he f hf
    have hs := filter_subset_filter (fun e : ℕ × ℂ => e.1 = i) h
    exact a.row_fixed (hs (mem_filter.mp he).1) (hs (mem_filter.mp hf).1) hj hn
      (mem_filter.mp he).2 (mem_filter.mp hf).2
  apply (sum_le_sum hh).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_ite_eq']
  split_ifs <;> omega

theorem fiber_charge (h : F ⊆ a.events H) (i : ℕ) :
    (∑ e ∈ fiber F i, charge (a.mult e)) ≤ 2*H*I.card := by
  apply le_trans _ (show H * (∑ e ∈ fiber F i, a.mult e) ≤ 2*H*I.card by
    linarith only [Nat.mul_le_mul_left H (a.fiber_sum h i)])
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  apply (charge_small _).trans
  rw [pow_two]
  exact Nat.mul_le_mul_right _ (a.event.mp (h (mem_filter.mp he).1)).2.2.2.2.le

theorem total_mult (h : F ⊆ a.events H) :
    ∑ e ∈ F, a.mult e ≤ 2*I.card^2 := by
  rw [rowsum (fun _ he => (a.event.mp (h he)).1)]
  apply (sum_le_card_nsmul _ _ _ (fun i _ => a.fiber_sum h i)).trans
  rw [smul_eq_mul]
  exact le_of_eq (by ring)

theorem total_count (h : F ⊆ a.events H) : F.card ≤ I.card^2 := by
  have hx := rowsum (g := fun _ => 1) (fun _ he => (a.event.mp (h he)).1)
  simp only [sum_const,smul_eq_mul,mul_one] at hx
  rw [hx,pow_two]
  exact sum_le_card_nsmul _ _ _ (fun i _ => a.fiber_count h i)

end Table

end Views

end Directions
