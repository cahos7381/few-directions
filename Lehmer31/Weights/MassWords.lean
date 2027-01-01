/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Weights.MassFibre

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace MeasureGrowth

/-! Evaluating a word at the operator preserves all coincidences at q. -/

open Polynomial Boundary.Words

variable {n : ℕ}

def wordValue (q : ℝ) (b : Bits n) : ℝ := binarySum (fun i => q^i.val) b

def wordPolynomial (b : Bits n) : ℤ[X] := ∑ i, if b i then X^i.val else 0

theorem wordValue_mem (q : ℝ) (b : Bits n) : wordValue q b ∈ words q n := by
  induction n with
  | zero => simp [wordValue,binarySum,words]
  | succ n ih =>
    refine mem_next.mpr ⟨_,ih (fun i => b i.succ),?_⟩
    simp only [wordValue,binarySum,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,pow_zero,
      pow_succ' q,mul_sum,mul_ite,mul_zero]
    cases b 0 <;> simp

theorem aeval_value (q : ℝ) (b : Bits n) : aeval q (wordPolynomial b) = wordValue q b := by
  unfold wordPolynomial wordValue binarySum
  rw [_root_.map_sum]
  refine sum_congr rfl fun i _ => ?_
  cases b i <;> simp

namespace Expansion

variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℝ} (D : Expansion V m)

theorem aeval_sample (u : V) (b : Bits n) :
    (aeval D.T ((wordPolynomial b).map (algebraMap ℤ ℂ))) u = D.sample u b := by
  unfold wordPolynomial sample binarySum
  rw [Polynomial.map_sum, _root_.map_sum,LinearMap.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  cases b i <;> simp

theorem coincidences {q : ℝ} (hi : IsIntegral ℤ q)
    (hD : aeval D.T ((minpoly ℤ q).map (algebraMap ℤ ℂ)) = 0)
    (u : V) {b c : Bits n} (h : wordValue q b = wordValue q c) : D.sample u b = D.sample u c := by
  have hz : aeval q (wordPolynomial b - wordPolynomial c) = 0 := by
    rw [_root_.map_sub,aeval_value,aeval_value,h,sub_self]
  have hd := Polynomial.map_dvd (algebraMap ℤ ℂ) (minpoly.isIntegrallyClosed_dvd hi hz)
  have he := _root_.map_dvd (aeval D.T) hd
  rw [hD,zero_dvd_iff,Polynomial.map_sub,_root_.map_sub,sub_eq_zero] at he
  rw [←D.aeval_sample,←D.aeval_sample,he]

end Expansion

end MeasureGrowth

end Directions.Critical
