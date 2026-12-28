module

public import Directions.Reduction.HermiteTwin

/-!
# The transverse derivative at a matched projection
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Hermite

open scoped Classical
open Wiring Jet Polynomial Vista
variable {P S A : Finset ℂ} {x y z p q a b : ℂ} {t u d h r : ℝ}
  {n m k i j : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]} {Q R : ℝ[X][X]}

def prime (Q : ℝ[X][X]) (x : ℂ) := (derivative Q).eval (track x)

theorem prime_value (Q : ℝ[X][X]) (x : ℂ) (t : ℝ) :
    (prime Q x).eval t = (derivative (atTime t Q)).eval (level t x) := by
  rw [atTime,derivative_map]
  exact (level_value _ _ _).symm

theorem table_value (hq : Table P Q) (hx : x ∈ P) (t : ℝ) :
    (atTime t Q).eval (level t x) = ((Jet.weight P x).eval t)^2 := by
  rw [level_value,hq.2 _ hx,eval_pow]

theorem vacant (hp : Regular P) (hq : Table P Q) (hx : x ∈ P) (t : ℝ) :
    (atTime t Q).eval (level t x) = 0 ↔ x ∈ vacancy P t := by
  rw [table_value hq hx,sq_eq_zero_iff,weight_root hp hx,vacancy,mem_filter,and_iff_right hx]

theorem hit (hp : Regular P) (hq : Table P Q) (hx : x ∈ P) (hy : y ∈ P)
    (hne : x ≠ y) (ht : slope x y = t) :
    0 < (atTime t Q).eval (level t x) := by
  rw [table_value hq hx]
  apply sq_pos_of_ne_zero
  intro h
  exact (mem_sdiff.mp ((weight_root hp hx _).mp h)).2 (ht ▸ ray_mem hy hne)

theorem derivative_balance (hp : Regular P) (hq : Table P Q)
    (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) (ht : slope x y = t) :
    let B := rowProd ((P.erase x).erase y) t
    let A := atTime t Q
    let b := level t x
    (derivative A).eval b * B.eval b + 2*A.eval b*(derivative B).eval b = 0 := by
  dsimp
  apply mul_right_cancel₀ (show (rowProd ((P.erase x).erase y) t).eval (level t x) ≠ 0 by
    rw [rowProd_value];exact rest_nonzero hp hx hy hne ht)
  have h := pair_flat hp hq hx hy hne ht
  dsimp only at h
  rw [sq,derivative_mul,derivative_mul,eval_add,eval_mul,eval_mul,eval_mul,eval_add,eval_mul,
    eval_mul] at h
  rw [zero_mul]
  linarith only [h]

theorem log_prod (S : Finset ℂ) (t u : ℝ) (hn : (rowProd S t).eval u ≠ 0) :
    (derivative (rowProd S t)).eval u / (rowProd S t).eval u =
      ∑ z ∈ S, 1/(u-level t z) := by
  simp only [rowProd,derivative_prod_finset,derivative_sub,derivative_X,derivative_C,sub_zero,
    mul_one,eval_finsetSum,eval_prod,eval_sub,eval_X,eval_C] at hn ⊢
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro z hz
  rw [← prod_erase_mul S _ hz] at hn ⊢
  simpa only [mul_one] using mul_div_mul_left 1 (u-level t z) (left_ne_zero_of_mul hn)

theorem log_derivative (hp : Regular P) (hq : Table P Q)
    (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) (ht : slope x y = t) :
    (prime Q x).eval t / ((Jet.weight P x).eval t)^2 =
      -2 * ∑ z ∈ (P.erase x).erase y, 1/(level t x-level t z) := by
  have hn : (rowProd ((P.erase x).erase y) t).eval (level t x) ≠ 0 := by
    rw [rowProd_value];exact rest_nonzero hp hx hy hne ht
  rw [prime_value,← table_value hq hx,← log_prod _ _ _ hn]
  have ha := (hit hp hq hx hy hne ht).ne'
  have hl := derivative_balance hp hq hx hy hne ht
  dsimp only at hl
  field_simp
  linarith only [hl]

end Hermite

end Directions
