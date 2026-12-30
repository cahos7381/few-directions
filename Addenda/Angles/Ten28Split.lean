module

public import Addenda.Angles.Ten28Axis

/-!
# Coefficient integrality at a saturated finite set of roots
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

def poly (Y : Finset ℂ) : Polynomial ℂ := ∏ y ∈ Y, (X - C y)

theorem split {n : ℕ} {p : Polynomial ℂ} (hm : p.Monic) (hd : p.natDegree ≤ n)
    (he : ∀ y ∈ Y, p.eval y = 0) (hs : n ≤ Y.card) : p = poly Y ∧ Y.card = n := by
  have hu : Y.val ≤ p.roots := by
    apply (Multiset.le_iff_subset Y.nodup).mpr
    exact fun y hy => (Polynomial.mem_roots hm.ne_zero).mpr (he y hy)
  have hv : Y.card ≤ p.natDegree := (Multiset.card_le_card hu).trans (card_roots' p)
  have hg : (poly Y).natDegree = Y.card := natDegree_multiset_prod_X_sub_C_eq_card Y.val
  have hp : (poly Y).Monic := monic_prod_X_sub_C id Y
  have hh : poly Y ∣ p := (Multiset.prod_X_sub_C_dvd_iff_le_roots hm.ne_zero Y.val).mpr hu
  exact ⟨eq_of_monic_of_dvd_of_natDegree_le hp hm hh (by omega),by omega⟩

theorem integral_coeff (hh : 0 < h) (hy : ∀ y ∈ Y, y^h = 1) (i : ℕ) :
    IsIntegral ℤ ((poly Y).coeff i) := by
  induction Y using Finset.induction_on generalizing i with
  | empty =>
    simp only [poly,Finset.prod_empty,coeff_one]
    split
    · exact isIntegral_one
    exact isIntegral_zero
  | @insert y Y hmem ih =>
    have hj : ∀ t ∈ Y, t^h = 1 := fun t ht => hy _ (mem_insert_of_mem ht)
    have hz : IsIntegral ℤ y := IsIntegral.of_pow hh (by
      rw [hy y (mem_insert_self ..)]; exact isIntegral_one)
    rw [show poly (insert y Y) = (X-C y)*poly Y from Finset.prod_insert hmem,
      sub_mul,coeff_sub,coeff_C_mul]
    apply IsIntegral.sub _ (hz.mul (ih hj i))
    cases i with
    | zero => rw [coeff_X_mul_zero]; exact isIntegral_zero
    | succ k => rw [coeff_X_mul]; exact ih hj k

theorem constant_root (hy : ∀ y ∈ Y, y^h = 1) (he : Y.card = 6) :
    ((poly Y).coeff 0)^h = 1 := by
  rw [coeff_zero_eq_eval_zero,poly,eval_prod]
  simp only [eval_sub,eval_X,eval_C,zero_sub]
  rw [Finset.prod_neg (fun y : ℂ => y),he]
  norm_num
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one hy

end Directions.Ten28
