module

public import Lift30.Background.Orders.SightTally

/-!
# A local cubic inequality
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sight

open scoped Classical Pointwise
open Jet
variable {P A B S T U V W : Finset ℂ} {x y z a b c d e p q u v w : ℂ}
  {h m n k j l r s t L K : ℕ} {F : PlaneMap}

def tally (S : Finset ℂ) (z : ℂ) :=
  ∑ a∈S, ∑ b∈S, ∑ c∈S, readout a b c z

def weight3 (S : Finset ℂ) (z : ℂ) :=
  ∑ a∈S, ∑ b∈S, ∑ c∈S, signal a b c z

theorem reorder₁ (S : Finset ℂ) (z : ℂ) :
    (∑ a∈S, ∑ b∈S, ∑ c∈S, signal a c b z) = weight3 S z :=
  sum_congr rfl fun _ _ => sum_comm

theorem reorder₂ (S : Finset ℂ) (z : ℂ) :
    (∑ a∈S, ∑ b∈S, ∑ c∈S, signal b c a z) = weight3 S z := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem add_up (S : Finset ℂ) (z : ℂ) :
    S.card^3 ≤ tally S z + 3 * weight3 S z := by
  have h : (∑ _a∈S, ∑ _b∈S, ∑ _c∈S, 1:ℕ) ≤
      ∑ a∈S, ∑ b∈S, ∑ c∈S,
        (readout a b c z + signal a b c z + signal a c b z + signal b c a z) :=
    sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => accounting a b c z
  simp only [sum_const,smul_eq_mul,mul_one,sum_add_distrib] at h
  rw [reorder₁,reorder₂] at h
  unfold tally weight3 at *
  linarith only [h]

theorem subtract (he : n^3 ≤ r+3*s) (hs : s ≤ n^2*(k+2)) :
    (n-3*(k+2))^3 ≤ r := by
  by_cases ht : n ≤ 3*(k+2)
  · rw [Nat.sub_eq_zero_of_le ht]; simp
  have hb := Nat.sub_add_cancel (not_le.mp ht).le
  have hv := Nat.mul_le_mul_right (n-3*(k+2)) (Nat.pow_le_pow_left (Nat.sub_le n (3*(k+2))) 2)
  have hx := congrArg (fun u : ℕ => n^2*u) hb
  linarith only [hv,hx,he,hs]

theorem local_sum (hg : General P) (hh : 0<h) (hz : z∈P) (ht : thin P h k) :
    ((neighbors P h z).card-3*(k+2))^3 ≤ tally (neighbors P h z) z :=
  subtract (add_up _ _) (three_charge hg hh hz ht)

end Sight

end Directions
