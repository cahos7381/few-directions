module

public import Lift30.Background.Orders.SightMetric

/-!
# Rational directions expressed using the usual real argument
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

def rational (z : ℂ) := z≠0 ∧ ∃ t : ℚ, arg z = (t:ℝ)*Real.pi

theorem arg_code (hx : x≠0) : Directions.code x = Complex.exp (2*(arg x:ℂ)*I) := by
  have hx' : (‖x‖:ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  have he := congrArg (starRingEnd ℂ) (norm_mul_exp_arg_mul_I x)
  rw [map_mul,conj_ofReal,←exp_conj,map_mul,conj_ofReal,conj_I] at he
  calc
    _ = (‖x‖:ℂ) * Complex.exp ((arg x:ℂ)*I) /
        ((‖x‖:ℂ) * Complex.exp ((arg x:ℂ)* -I)) := by rw [he,norm_mul_exp_arg_mul_I,code]
    _ = _ := by rw [mul_div_mul_left _ _ hx',←exp_sub];congr 1;ring

theorem rational_iff : rational x ↔ ∃ h : ℕ, 0<h ∧ (Directions.code x)^h=1 := by
  constructor
  · rintro ⟨hx,t,ht⟩
    refine ⟨t.den,t.den_pos,?_⟩
    rw [arg_code hx,←exp_natCast_mul,exp_eq_one_iff,ht]
    refine ⟨t.num,?_⟩
    push_cast
    rw [Rat.cast_def]
    have hd : (t.den:ℂ)≠0 := Nat.cast_ne_zero.mpr t.den_pos.ne'
    field_simp
  rintro ⟨h,hh,he⟩
  have hn := unit_ne (roots_unit hh ((mem_roots hh).mpr he))
  have hx : x≠0 := fun e => hn (by simp [e,code])
  rw [arg_code hx,←exp_natCast_mul,exp_eq_one_iff] at he
  obtain ⟨m,hm⟩ := he
  refine ⟨hx,(m:ℚ)/h,ofReal_injective ?_⟩
  push_cast
  have hd : (h:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  field_simp
  apply mul_right_cancel₀ I_ne_zero
  linear_combination hm/2

def rationalCodes (P : Finset ℂ) :=
  (codes P).filter fun d => ∃ h : ℕ, 0<h ∧ d^h=1

def countPairs (P : Finset ℂ) :=
  ∑ z∈P, (P.filter (fun x => rational (x-z))).card

end Sight

end Directions
