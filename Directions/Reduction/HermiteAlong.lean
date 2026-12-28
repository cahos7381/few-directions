module

public import Directions.Reduction.HermiteFlow

/-!
# Longitudinal derivative on the lines of a real polynomial table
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

def along (Q : ℝ[X][X]) (x : ℂ) :=
  derivative (Q.eval (track x)) - C x.re * prime Q x

theorem along_C (F : ℝ[X]) (x : ℂ) : along (C F) x = derivative F := by
  simp [along,prime]

theorem along_X (x : ℂ) : along X x = 0 := by
  simp [along,prime,track,derivative_mul]

theorem along_mul (Q R : ℝ[X][X]) (x : ℂ) :
    along (Q*R) x = along Q x * R.eval (track x) + Q.eval (track x) * along R x := by
  simp only [along,prime,derivative_mul,eval_add,eval_mul]
  ring

theorem along_power (k : ℕ) (x : ℂ) : along (X^k) x = 0 := by
  induction k with
  | zero => simp [along,prime]
  | succ k h => rw [pow_succ,along_mul,h,along_X,zero_mul,mul_zero,add_zero]

theorem along_add (Q R : ℝ[X][X]) (x : ℂ) :
    along (Q+R) x = along Q x + along R x := by
  simp only [along,prime,map_add,eval_add]
  ring

theorem along_node (h : (track x).eval t = (track y).eval t) (Q : ℝ[X][X]) :
    (along Q x).eval t = (along Q y).eval t := by
  induction Q using Polynomial.induction_on with
  | C p => rw [along_C,along_C]
  | add Q R ih ig => rw [along_add,along_add,eval_add,eval_add,ih,ig]
  | monomial n F _ =>
    rw [along_mul,along_mul,along_C,along_C,along_power,along_power,mul_zero,mul_zero,add_zero,
      add_zero,eval_pow,eval_pow,eval_X,eval_X,eval_mul,eval_mul,eval_pow,eval_pow,h]

theorem along_table (hq : Table P Q) (hx : x ∈ P) (t : ℝ) :
    (along Q x).eval t = 2*(Jet.weight P x).eval t * (derivative (Jet.weight P x)).eval t -
      x.re * (prime Q x).eval t := by
  rw [along,hq.2 _ hx,derivative_pow,eval_sub,eval_mul,eval_mul,eval_pow,eval_C,eval_mul,eval_C]
  norm_num

end Hermite

end Directions
