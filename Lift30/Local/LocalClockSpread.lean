module

public import Lift30.Local.LocalClockPairs
public import Lift30.Local.LocalLive

/-! # A linear number of labels in a multiplicative annulus

The inner radius is attained by a clock entry. It is temporarily allowed
to be zero, until the escape estimate is applied. -/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift.LocalTriangle
open Directions.LatticeGap

variable {E : Type*} [NormedField E] {S : ℤ → E} {C : ℝ} {I J : Finset ℤ}
  {d n : ℕ}

def bandRow (S : ℤ → E) (C : ℝ) (J : Finset ℤ) (i : ℤ) :=
  J.filter (ratio S C i)

theorem rows_card (S : ℤ → E) (C : ℝ) (I J : Finset ℤ) :
    (records I J (fun _ => ratio S C)).card =
      I.card * ∑ i ∈ J, (bandRow S C J i).card := by
  simp only [records,bandRow,card_filter,sum_product]
  rw [← Nat.nsmul_eq_mul,← sum_const]

theorem principal_row (hn : 0 < n) (hI : I ⊆ ranks n)
    (hc : n^3 ≤ 3 * (records I (Tail.axis (d*n)) (fun _ => ratio S C)).card) :
    ∃ i : ℤ, n ≤ (9*(2*d+1))*(bandRow S C (Tail.axis (d*n)) i).card := by
  let J := Tail.axis (d*n)
  have hj : J.Nonempty := ⟨0,mem_Icc.mpr (by omega)⟩
  obtain ⟨i,_,hi⟩ := exists_max_image J (fun i => (bandRow S C J i).card) hj
  have hb : (∑ k ∈ J, (bandRow S C J k).card) ≤ J.card*(bandRow S C J i).card := by
    simpa only [sum_const,smul_eq_mul] using sum_le_sum (s:=J) hi
  have h₀ : I.card ≤ 3*n :=
    (card_le_card hI).trans (by rw [ranks_card]; omega)
  have h₁ : J.card ≤ (2*d+1)*n := by
    rw [show J = Tail.axis (d*n) from rfl,Tail.size_axis,add_mul]
    rw [← mul_assoc,one_mul]
    omega
  rw [rows_card] at hc
  refine ⟨i,Nat.le_of_mul_le_mul_left ?_ (show 0 < n^2 by positivity)⟩
  rw [show n^2*n = n^3 by ring]
  apply hc.trans
  apply (Nat.mul_le_mul_left 3 (Nat.mul_le_mul h₀
    (hb.trans (Nat.mul_le_mul_right _ h₁)))).trans
  change _ ≤ n^2*(9*(2*d+1)*(bandRow S C J i).card)
  exact le_of_eq (by ring)

theorem clock_spread (hC : 0 < C) (hn : 0 < n) (hI : I ⊆ ranks n)
    (hc : n^3 ≤ 3 * (records I (Tail.axis (d*n)) (fun _ => ratio S C)).card) :
    ∃ (a : ℤ) (T : Finset ℤ), T ⊆ intWindow d n ∧
      1/(9*(2*(d:ℝ)+1))*n ≤ (T.card:ℝ) ∧ ∀ i ∈ T,
      ‖S a‖ ≤ ‖S i‖ ∧ ‖S i‖ ≤ C^2*‖S a‖ := by
  obtain ⟨i,hi⟩ := principal_row hn hI hc
  let T := bandRow S C (Tail.axis (d*n)) i
  have ht : T.Nonempty := by
    rw [← card_pos]
    by_contra! hh
    have he : T.card = 0 := Nat.eq_zero_of_le_zero hh
    change n ≤ 9*(2*d+1)*T.card at hi
    rw [he,mul_zero] at hi
    omega
  obtain ⟨a,ha,h⟩ := exists_min_image T (fun j => ‖S j‖) ht
  refine ⟨a,T,filter_subset ..,?_,?_⟩
  · rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast hi
  intro j hj
  refine ⟨h j hj,?_⟩
  have h₁ : ratio S C i j := (mem_filter.mp hj).2
  have h₂ : ratio S C i a := (mem_filter.mp ha).2
  rw [sq,mul_assoc]
  exact h₁.2.trans (mul_le_mul_of_nonneg_left h₂.1 hC.le)

end Directions.BandGap.Lift.LocalTriangle
