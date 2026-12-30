module

public import Addenda.Angles.Ten28Sextic

/-!
# Frobenius transport and the reflection-ratio cubic
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.Ten28

variable {h : ℕ} {S : Finset (ℂ × ℂ)} {d e f D : ℂ}
variable {z w : ℂ} {σ : ℂ ≃+* ℂ}
variable {a b c r t u v : ℂ}
variable {x y k : ℂ} {Y : Finset ℂ}


open Polynomial

theorem pair_formula (he : (2-z)*t = 1) (hf : (2-next z)*u = 1) :
    t^2 = (4*t-1)*u := by
  unfold next at hf
  linear_combination ((2+z)*t-1)*u*he - t^2*hf

theorem eval_zero (ha : a ≠ 0) (hd : d ≠ 0) (hy : y ≠ 0)
    (he : slot a b c y ^ 2 = (4*slot a b c y - 1)*slot d e f (y^2)) :
    (test a b c d e f).P.eval y = 0 := by
  suffices hf : 4*a*d*(test a b c d e f).P.eval y = 0 by
    exact (mul_eq_zero.mp hf).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) ha) hd)
  rw [show 4*a*d*(test a b c d e f).P.eval y =
      y^3*((4*slot a b c y - 1)*slot d e f (y^2)-slot a b c y^2) by
        simp only [test,Six.P,slot,eval_add,eval_mul,eval_pow,eval_X,eval_C]
        field_simp
        ring]
  rw [he,sub_self,mul_zero]

theorem Sample.tested (s : Sample Y h a b c) (hs : Square h σ) (hy : y ∈ Y) :
    (test a b c (σ a) (σ b) (σ c)).P.eval y = 0 := by
  obtain ⟨ha,he⟩ := s.level hs hy
  have hf := congrArg σ he
  rw [map_mul,map_sub,map_ofNat,ha.move,map_one,slot,map_add,map_add,map_mul,map_div₀,
    hs y (s.root y hy)] at hf
  exact eval_zero s.first (show σ a ≠ 0 by simpa using s.first) (s.ne hy)
    (pair_formula he hf)

theorem cubic (ha : a ≠ 0) (hd : d ≠ 0) :
    let H := test a b c d e f
    (c/a)^3 - H.s₄*(c/a)^2 + H.s₂*(c/a) - H.s₀ = 0 := by
  simp only [test]
  field_simp
  ring

theorem constant (ha : a ≠ 0) (hd : d ≠ 0) :
    (test a b c d e f).s₀ = (c/a)*(f/d) := by
  simp only [test]
  field_simp

theorem linear (ha : a ≠ 0) (hd : d ≠ 0) :
    let H := test a b c d e f
    ((c/a)^2-f/d)*a = 4*d*(f/d*H.s₅-H.s₁) := by
  simp only [test]
  field_simp
  ring

end Directions.Ten28
