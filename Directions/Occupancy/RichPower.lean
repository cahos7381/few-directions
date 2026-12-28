module

public import Directions.Occupancy.RichParams

/-!
# Converting one power inequality into the two numerical requirements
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


def wide (s α β c C n v : ℕ) :=
  (3*(divisor C*c))^(2*s+2*α)*n^(s+β) ≤ v^(2*s+2*α)

structure Input (s α β c : ℕ) : Prop where
  exp : 8*α ≤ s
  pow : 0 < α
  min : 10 ≤ c
  ratio : 2*(2*s+2*α) ≤ 3*(s+β)
  bound : Estimate s α β c

namespace Input
variable (g' : Input s α β c)
include g'

theorem power : 0 < 2*s+2*α := by have := g'.pow;omega

theorem huge (hC : 0<C) : 10^15 ≤ divisor C*c :=
  Nat.mul_le_mul (Nat.le_mul_of_pos_right (10^14) (pow_pos hC 3)) g'.min

theorem length (hC : 0<C) (hn : 0<n) (hl : wide s α β c C n v) : 10^15 ≤ v := by
  have hh := g'.huge hC
  apply le_trans hh
  apply Tenth.monotone_pow g'.power.ne'
  apply le_trans _ hl
  exact le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.le_mul_of_pos_right _ (pow_pos hn _))

theorem enough (hC : 0<C) (hn : 0<n) (hr : r≤n) (hv : v≤3*r)
    (hl : wide s α β c C n v) : Range s α β c C n r := by
  have hp := g'.power
  have hs := g'.huge hC
  have hc : 0 < divisor C*c := by omega
  have he : (divisor C*c)^(2*s+2*α) * n^(s+β) ≤ r^(2*s+2*α) := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (by decide : 0 < 3) (2*s+2*α))
    have hx := le_trans hl (Nat.pow_le_pow_left hv _)
    rw [mul_pow,mul_pow 3 r,mul_assoc] at hx
    exact hx
  refine ⟨g'.exp,g'.pow,g'.min,hC,hn,hr,?_,
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc (show s≤2*s+2*α by omega))).trans he⟩
  apply Tenth.monotone_pow hp.ne'
  calc
    _ = (divisor C*c)^(2*(2*s+2*α))*n^(2*(2*s+2*α)) := by rw [mul_pow,←pow_mul,←pow_mul]
    _ ≤ (divisor C*c)^((2*s+2*α)*3)*n^((s+β)*3) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right hc (by omega))
        (Nat.pow_le_pow_right hn (by rw [mul_comm (s+β)];exact g'.ratio))
    _ = ((divisor C*c)^(2*s+2*α)*n^(s+β))^3 := by rw [pow_mul (divisor C*c),pow_mul n,mul_pow _ _ 3]
    _ ≤ (r^(2*s+2*α))^3 := Nat.pow_le_pow_left he _
    _ = _ := pow_right_comm .. 

end Input

end Rich

end Views

end Directions
