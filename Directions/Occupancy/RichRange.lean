module

public import Directions.Occupancy.RichEnergy

/-!
# Picking a threshold between the incidence scale and the direction bound
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

variable {I : Finset ℕ} {R : ℕ → Finset Key} {q n k j i L H T U : ℕ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {l : ℂ}


variable {D : Finset ℝ} {P S O X Y Z : Finset ℂ} {z u : Coeff}
    {B : ℕ → Finset ℂ} {Q : ℕ × ℂ → Coeff} {A : ℕ × ℂ → Finset ℂ}
    {a : Scene S P D} {b : Table I R n q}
    {C o V p' r s w m c d J K M N W j' s' v x y t g α β γ μ : ℕ}

namespace Rich


def divisor (C : ℕ) := 10^14*C^3

structure Range (s α β c C n r : ℕ) : Prop where
  exp : 8*α ≤ s
  pow : 0 < α
  min : 10 ≤ c
  factor : 0<C
  pos : 0<n
  le : r ≤ n
  cube : (divisor C*c)^2*n^2 ≤ r^3
  main : (divisor C*c)^s*n^(s+β) ≤ r^(2*s+2*α)

namespace Range
variable (h : Range s α β c C n r)
include h

theorem budget : (divisor C*c)^2*n ≤ r^2 := by
  apply Nat.le_of_mul_le_mul_right _ h.pos
  calc
    _ = (divisor C*c)^2*n^2 := by ring
    _ ≤ r^3 := h.cube
    _ ≤ r^2*n := by rw [pow_succ];exact Nat.mul_le_mul_left _ h.le

theorem base : 10^14 ≤ divisor C := Nat.le_mul_of_pos_right _ (pow_pos h.factor 3)

theorem coarse : (divisor C*c)^2 ≤ r := by
  apply Nat.le_of_mul_le_mul_right _ h.pos
  exact h.budget.trans (by rw [pow_two];exact Nat.mul_le_mul_left _ h.le)

theorem big : 10^28 ≤ r := by
  have hm : divisor C ≤ divisor C*c := Nat.le_mul_of_pos_right _ (by have := h.min;omega)
  exact (Nat.pow_le_pow_left (h.base.trans hm) 2).trans h.coarse

theorem rows : ∃ H, 0 < H ∧ 10^10*r ≤ H^4 ∧ H^2 ≤ r := by
  have hr : 0<r := by have := h.big;omega
  obtain ⟨H,hH,hl,hu⟩ := Tenth.Range.root (by positivity : 0 < 10^10*r) (by decide : 4 ≠ 0)
  refine ⟨H,hH,hl,Tenth.monotone_pow (by decide : 2 ≠ 0) ?_⟩
  linarith only [hu,Nat.mul_le_mul_right r h.big]

theorem threshold : ∃ J, c≤J ∧ r^2 ≤ divisor C*n*J ∧ divisor C*n*J ≤ 2*r^2 := by
  have hc := h.min
  have hn := h.pos
  have hd := h.base
  have hp : 0 < divisor C*n := Nat.mul_pos (by omega) hn
  have he : divisor C*n*c ≤ r^2 := by
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans h.budget
  have hu : divisor C*n ≤ r^2 := le_trans (Nat.le_mul_of_pos_right _ (by omega : 0<c)) he
  refine ⟨r^2/(divisor C*n)+1,?_,?_,?_⟩
  · exact Nat.le_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_comm]))
  · rw [mul_comm (divisor C*n)]
    exact ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)).le
  rw [mul_add,mul_one]
  have := Nat.mul_div_le (r^2) (divisor C*n)
  omega

end Range

end Rich

end Views

end Directions
