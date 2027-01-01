/-
Few Directions Project. Apache-2.0.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Kronecker substitution with a growing gap between successive exponents. -/

namespace ComplexGap

namespace Transfer

open MvPolynomial

variable {d m n : ℕ} {q : Fin d → ℂ} {b : ℂ}

def code (m : ℕ) (a : Fin d → ℕ) := ∑ i,m^i.val*a i

theorem code_step (m : ℕ) (a : Fin (d+1) → ℕ) :
    code m a=a 0+m*code m (fun i : Fin d => a i.succ) := by
  simp only [code,Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,
    pow_succ',mul_assoc,mul_sum]

theorem code_inj (a a' : Fin d → ℕ) (ha : ∀ i,a i<m) (ha' : ∀ i,a' i<m)
    (he : code m a=code m a') : a=a' := by
  induction d with
  | zero => exact Subsingleton.elim _ _
  | succ d ih =>
    rw [code_step,code_step] at he
    have h := congrArg (·%m) he
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (ha 0),Nat.mod_eq_of_lt (ha' 0)] at h
    rw [h] at he
    have hp : 0<m := Nat.zero_lt_of_lt (ha 0)
    have ht := ih (fun i : Fin d => a i.succ) (fun i : Fin d => a' i.succ)
      (fun i => ha _) (fun i => ha' _) (Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel he))
    funext i
    cases i using Fin.cases with
    | zero => exact h
    | succ i => exact congrFun ht i

theorem code_separates (E : Finset (Fin d →₀ ℕ)) :
    ∀ᶠ n : ℕ in atTop,Set.InjOn (fun a : Fin d →₀ ℕ => code (n+1) a) ↑E := by
  let M := E.sup fun a => univ.sup (fun i => a i)
  filter_upwards [eventually_ge_atTop M] with n hn
  have h (a : Fin d →₀ ℕ) (ha : a∈E) (i : Fin d) : a i<n+1 := by
    apply Nat.lt_succ_of_le
    exact (le_sup (f:=fun i => a i) (mem_univ i)).trans ((le_sup
      (f:=fun a : Fin d →₀ ℕ => univ.sup (fun i => a i)) ha).trans hn)
  intro a ha b hb he
  exact DFunLike.coe_injective (code_inj a b (h a ha) (h b hb) he)

def tuple (b : ℂ) (n : ℕ) (i : Fin d) := b^(n*(n+1)^i.val)

theorem term (b : ℂ) (n : ℕ) (a : Fin d →₀ ℕ) :
    ∏ i∈a.support,(tuple b n i)^(a i) = b^(n*code (n+1) a) := by
  have hs : ∏ i∈a.support,(tuple b n i)^(a i) = ∏ i,(tuple b n i)^(a i) :=
    Finsupp.prod_fintype a (fun i j => (tuple b n i)^j) (by simp)
  rw [hs,code,mul_sum,←Finset.prod_pow_eq_pow_sum]
  simp only [tuple,←pow_mul,Nat.mul_assoc]

end Transfer

end ComplexGap

end Directions.Critical
