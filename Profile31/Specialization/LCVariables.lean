/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Specialization.LCPrimitive
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Equation

/-! Regard a relation as a polynomial over the independent coordinates. -/

open MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin
variable {d : ℕ} {q : Fin d → ℂ} {u : ℂ}

abbrev BaseField (q : Fin d → ℂ) := IntermediateField.adjoin ℚ (Set.range q)

def inc (h : AlgebraicIndependent ℚ q) :
    MvPolynomial (Fin d) ℚ →+* BaseField q :=
  (algebraMap (Algebra.adjoin ℚ (Set.range q)) (BaseField q)).comp h.aevalEquiv.toRingEquiv.toRingHom

theorem inc_eval (h : AlgebraicIndependent ℚ q) (p : MvPolynomial (Fin d) ℚ) :
    (inc h p : ℂ) = aeval q p := rfl

theorem eval_equation (h : AlgebraicIndependent ℚ q) (u : ℂ)
    (P : MvPolynomial (Option (Fin d)) ℚ) :
    Polynomial.aeval u (Polynomial.map (inc h) (optionEquivLeft ℚ (Fin d) P)) =
      aeval (fun i : Option (Fin d) => i.elim u q) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [optionEquivLeft_C,Polynomial.map_C,Polynomial.aeval_C,aeval_C]
    exact (inc_eval h _).trans (aeval_C ..)
  | add a b ha hb =>
    rw [map_add,Polynomial.map_add,map_add,ha,hb,map_add]
  | mul_X f i ih =>
    rw [map_mul,Polynomial.map_mul,map_mul,ih,map_mul,aeval_X]
    congr 1
    cases i with
    | none => rw [optionEquivLeft_X_none,Polynomial.map_X,Polynomial.aeval_X];rfl
    | some i =>
      rw [optionEquivLeft_X_some,Polynomial.map_C,Polynomial.aeval_C]
      exact (inc_eval h _).trans (aeval_X ..)

theorem differentiate (P : MvPolynomial (Option (Fin d)) ℚ) :
    optionEquivLeft ℚ (Fin d) (pderiv none P) =
      Polynomial.derivative (optionEquivLeft ℚ (Fin d) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [pderiv_C,map_zero,optionEquivLeft_C,Polynomial.derivative_C]
  | add a b ha hb =>
    rw [map_add,map_add,ha,hb,map_add,map_add]
  | mul_X f i ih =>
    rw [pderiv_mul,map_add,map_mul,map_mul,ih,map_mul,Polynomial.derivative_mul]
    cases i with
    | none => rw [pderiv_X_self,map_one,optionEquivLeft_X_none,Polynomial.derivative_X]
    | some i =>
      rw [pderiv_X_of_ne (by simp : some i≠none),map_zero,optionEquivLeft_X_some,Polynomial.derivative_C]

end Equation

end ComplexGap

end Directions.Critical
