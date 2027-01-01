/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGNear

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

/-! Count ordered pairs of points with a given difference. -/

variable {A B : Finset ℂ} {r : ℕ}

theorem translation_cap (h : Moves A r B) : B.card * (A.card-r) ≤ A.card * A.card := by
  calc
    _ = ∑ _ ∈ B, (A.card-r) := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ t ∈ B, (A.filter fun x => x+t ∈ A).card :=
      sum_le_sum fun t ht => survivors (h t ht)
    _ = ∑ x ∈ A, (B.filter fun t => x+t ∈ A).card := by
      simp_rw [card_filter]
      rw [Finset.sum_comm]
    _ ≤ ∑ _x ∈ A, A.card := by
      apply sum_le_sum
      intro x _
      apply card_le_card_of_injOn (x+·)
      · exact fun _ ht => (mem_filter.mp ht).2
      exact fun _ _ _ _ he => add_left_cancel he
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem packing (h : Moves A r B) (hk : 2*r < A.card) : B.card ≤ 2*A.card := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < A.card-r by omega)
  calc
    _ ≤ A.card * A.card := translation_cap h
    _ ≤ A.card * (2*(A.card-r)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

end ComplexGap

end Directions.Critical
