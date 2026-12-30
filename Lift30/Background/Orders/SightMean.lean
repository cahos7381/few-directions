module

public import Lift30.Background.Orders.SightSum

/-!
# From cubic neighbourhoods to the total number of directed pairs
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

theorem tangent (x y : ℕ) : 3*y^2*x ≤ x^3+2*y^3 := by
  zify
  nlinarith only [mul_nonneg (sq_nonneg ((x:ℤ)-y))
    (show 0 ≤ (x:ℤ)+2*y by positivity)]

theorem jensen {α : Type*} (A : Finset α) (f : α → ℕ) :
    (∑ a∈A, f a)^3 ≤ A.card^2 * ∑ a∈A, f a^3 := by
  rcases eq_empty_or_nonempty A with h|h
  · simp [h]
  have ht := sum_le_sum (s:=A) (fun a _ => tangent (A.card*f a) (∑ a∈A, f a))
  simp only [mul_pow,sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at ht
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr h)
  linarith only [ht]

def edges (P : Finset ℂ) (h : ℕ) := ∑ z∈P, (neighbors P h z).card

theorem surplus (P : Finset ℂ) (h d : ℕ) :
    edges P h - P.card*d ≤ ∑ z∈P, ((neighbors P h z).card-d) := by
  have he := sum_le_sum (s:=P) (fun z _ =>
    show (neighbors P h z).card ≤ ((neighbors P h z).card-d)+d by omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at he
  exact Nat.sub_le_iff_le_add.mpr he

theorem graph (hg : General P) (hh : 0<h) (ht : thin P h k) :
    (edges P h - P.card*(3*(k+2)))^3 ≤ P.card^5 * charge := by
  have hx := (Nat.pow_le_pow_left (surplus P h (3*(k+2))) 3).trans
    (jensen P (fun z => (neighbors P h z).card - 3*(k+2)))
  refine hx.trans ((Nat.mul_le_mul_left _ (total_bound hg hh ht)).trans_eq ?_)
  ring

end Sight

end Directions
