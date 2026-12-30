module

public import Addenda.Results.JamisonAngleGrid

/-!
# The Cramer period of a single strict inequality has no dimension factor
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleRay

open scoped Classical
open Matrix
variable {n m k h r : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {u v w : Fin n → ℤ} {s t : Finset (Fin n)}
variable {ι : Type} {R : ι → Fin n → ℝ} {b : ι → ℝ} {B : Finset ι}
    {x y d : Fin n → ℝ}
open AngleGrid

variable {p : Fin (n+1) → ℤ} {M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ}

def fee (p r : Fin (n+1) → ℤ) : ℤ := if r=p then 1 else 0

theorem single_cost (hd : (extend M).det≠0)
    (hb : ∀ i,M i≠p → band (M i ∘ Fin.succ)) :
    |(M.updateCol 0 (fun i => fee p (M i))).det|≤(2:ℤ)^n := by
  have hi : Function.Injective M := by
    intro i j h
    by_contra he
    exact hd (det_zero_of_row_eq he (by ext k;simp [extend,h]))
  rw [det_succ_column_zero]
  by_cases h : ∃ i,M i=p
  · obtain ⟨i,he⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · rw [updateCol_self,fee,ite_eq_left he,mul_one,
        abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      apply band_det
      intro j
      have hv := hb (i.succAbove j) (fun hj => i.succAbove_ne j (hi (hj.trans he.symm)))
      have heq : ((M.updateCol 0 fun i => fee p (M i)).submatrix i.succAbove Fin.succ j)=
          M (i.succAbove j) ∘ Fin.succ := by
        ext k
        simp only [submatrix_apply,Function.comp_apply,updateCol_ne (Fin.succ_ne_zero k)]
      rw [heq]
      exact hv
    intro j _ hn
    have hj : M j≠p := fun hj => hn (hi (hj.trans he.symm))
    rw [updateCol_self,fee,ite_eq_right hj,mul_zero,zero_mul]
  push Not at h
  simp only [updateCol_self,fee,ite_eq_right (h _),mul_zero,zero_mul,
    sum_const_zero,abs_zero]
  positivity

end AngleRay

end Directions
