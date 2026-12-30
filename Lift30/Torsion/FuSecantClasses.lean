/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuSecantPower

/-!
# Linear and quadratic equations in the ordinary and shifted layers
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu

open scoped ComplexConjugate

variable {m : ℕ} {r e : ℂ} {σ : ℂ ≃+* ℂ}

namespace Secant

theorem val_ne (a : Secant m e r) : 1+a.value ≠ 0 := by
  intro hh
  apply pow_ne_zero 2 a.proper
  linear_combination 2*(a.x*a.y)*hh + a.product_sum

theorem factor_ne (a : Secant m e r) : 2*(a.x*a.y) ≠ 0 :=
  mul_ne_zero two_ne_zero a.pair_nonzero

theorem ordinary_same (a : Secant m 1 r) (hm : 0 < m) (hσ : Squaring m σ) (hs : a.same) :
    a.value*(a.x^m*σ r-r^2) = r^2-1 := by
  have hh := a.same_powered hm (by norm_num) hσ hs
  rw [one_mul,a.product_sum,a.sum_squares] at hh
  apply mul_left_cancel₀ a.factor_ne
  linear_combination a.x^m*hh + 2*(a.x*a.y)*(r^2*(1+a.value)-1)*a.left_square

theorem ordinary_cross (a : Secant m 1 r) (hm : 0 < m) (hσ : Squaring m σ) (hs : ¬a.same) :
    (-a.value)*((σ r)^2-r^4) = 2*r^2-r^4-(σ r)^2 := by
  have hh := congrArg (fun z : ℂ => z^2) (a.opposite_powered hm (by norm_num) hσ hs)
  rw [one_mul,mul_pow (σ r),mul_pow (a.x^m),a.left_square,one_mul,
    a.product_diff,a.difference_squares] at hh
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 a.factor_ne) a.val_ne)
  linear_combination -hh

theorem shifted_same (a : Secant m (-1) r) (hm : 0 < m) (hσ : Squaring m σ) (hs : a.same) :
    (r^4+(σ r)^2)*a.value^2 + 2*r^2*(r^2-1)*a.value + ((r^2-1)^2-(σ r)^2) = 0 := by
  have hh := congrArg (fun z : ℂ => z^2) (a.same_powered hm (by norm_num) hσ hs)
  rw [neg_one_mul,←sub_eq_add_neg,mul_pow (σ r),mul_pow (a.x^m),a.left_square,
    a.product_diff,a.sum_squares] at hh
  apply mul_left_cancel₀ (pow_ne_zero 2 a.factor_ne)
  linear_combination hh

theorem shifted_cross (a : Secant m (-1) r) (hm : 0 < m) (hσ : Squaring m σ) (hs : ¬a.same) :
    (r^4+(σ r)^2)*a.value^2 + 2*r^2*(r^2-1)*a.value + r^2*(r^2-2) = 0 := by
  have hh := congrArg (fun z : ℂ => z^2) (a.opposite_powered hm (by norm_num) hσ hs)
  rw [neg_one_mul,sub_neg_eq_add,mul_pow (σ r),mul_pow (a.x^m),a.left_square,
    a.product_sum,a.difference_squares] at hh
  apply mul_left_cancel₀ (pow_ne_zero 2 a.factor_ne)
  linear_combination hh

theorem positive_angle (a : Secant m e r) (h : (a.x*a.y)^m = 1) :
    CosineAt m a.value := ⟨_,h,rfl⟩

theorem negative_angle (a : Secant m e r) (hm : Odd m) (h : (a.x*a.y)^m = -1) :
    CosineAt m (-a.value) :=
  ⟨-(a.x*a.y),by rw [hm.neg_pow,h,neg_neg],(cosine_neg _).symm⟩

end Secant


end Fu

end Directions.BandGap.Lift

