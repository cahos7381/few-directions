module

public import Directions.Reduction.MaxVolVander

/-!
# Elementary inverse bounds from polynomial coefficients
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace MaxVol

open Matrix
open scoped Classical Matrix
variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype τ]
variable {A B C T : Matrix ι ι ℂ} {k : ℕ} {a b ε : ℝ}

open Polynomial
variable {l : ℕ} {z d : Fin l → ℂ} {y e : κ → ℂ}

omit [Fintype κ] in
theorem product_coefficient (s : Finset κ) (y : κ → ℂ) (k : ℕ) :
    ‖(∏ j ∈ s, (X - Polynomial.C (y j))).coeff k‖ ≤ ∏ j ∈ s, (1 + ‖y j‖) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
      simp only [prod_empty, Polynomial.coeff_one]
      split <;> simp
  | @insert i s hi ih =>
      rw [prod_insert hi, prod_insert hi, sub_mul, coeff_sub, coeff_C_mul, add_mul, one_mul]
      apply (norm_sub_le _ _).trans
      apply add_le_add
      · cases k with
        | zero =>
            rw [coeff_X_mul_zero, norm_zero]
            exact prod_nonneg fun _ _ => by positivity
        | succ k =>
            rw [coeff_X_mul]
            exact ih k
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (ih k) (norm_nonneg _)

theorem basis_coefficient (z : Fin l → ℂ) (i : Fin l) (k : ℕ) :
    ‖(Lagrange.basis univ z i).coeff k‖ ≤
      (∏ j ∈ univ.erase i, (1 + ‖z j‖)) / (∏ j ∈ univ.erase i, ‖z i - z j‖) := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, prod_mul_distrib, ← map_prod,
    coeff_C_mul, prod_inv_distrib, norm_mul, norm_inv, norm_prod]
  rw [div_eq_mul_inv, mul_comm _ (∏ j ∈ univ.erase i, ‖z i - z j‖)⁻¹]
  exact mul_le_mul_of_nonneg_left (product_coefficient _ _ _)
    (inv_nonneg.mpr (prod_nonneg fun _ _ => norm_nonneg _))

theorem inverse_formula (hz : Function.Injective z) (hd : ∀ i, d i ≠ 0) :
    (columns l z d)⁻¹ = Matrix.of fun i j => (Lagrange.basis univ z i).coeff j.val / d i := by
  apply Matrix.inv_eq_right_inv
  ext i j
  have h := Lagrange.eq_interpolate (s := univ) hz.injOn (f := (X : ℂ[X]) ^ i.val)
    (by rw [degree_X_pow, card_univ, Fintype.card_fin]; exact_mod_cast i.isLt)
  apply_fun (fun p : ℂ[X] => p.coeff j.val) at h
  simp only [coeff_X_pow, Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul,
    eval_pow, eval_X] at h
  have he : (if i = j then (1 : ℂ) else 0) = if j.val = i.val then 1 else 0 := by
    simp only [Fin.val_inj, eq_comm]
  rw [Matrix.mul_apply, Matrix.one_apply, he, h]
  apply sum_congr rfl
  intro u _
  simp only [columns, Matrix.of_apply]
  have hu := hd u
  field_simp

theorem inverse_bound (hz : Function.Injective z) (hd : ∀ i, d i ≠ 0)
    (i j : Fin l) :
    ‖(columns l z d)⁻¹ i j‖ ≤
     ((∏ u ∈ univ.erase i, (1 + ‖z u‖)) / (∏ u ∈ univ.erase i, ‖z i - z u‖)) / ‖d i‖ := by
  rw [inverse_formula hz hd, Matrix.of_apply, norm_div]
  exact div_le_div_of_nonneg_right (basis_coefficient _ _ _) (norm_nonneg _)

end MaxVol

end Directions
