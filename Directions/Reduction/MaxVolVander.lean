module

public import Directions.Reduction.MaxVolBound
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Weighted Vandermonde columns and their exact replacement costs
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

def columns (l : ℕ) (y e : κ → ℂ) : Matrix (Fin l) κ ℂ :=
  Matrix.of fun i j => y j ^ i.val * e j

def coordinates (z d : Fin l → ℂ) (y e : κ → ℂ) : Matrix (Fin l) κ ℂ :=
  Matrix.of fun i j => (e j / d i) * (Lagrange.basis univ z i).eval (y j)

theorem matrix_form (z d : Fin l → ℂ) :
    columns l z d = (vandermonde z)ᵀ * Matrix.diagonal d := by
  ext i j
  rw [Matrix.mul_diagonal]
  rfl

theorem determinant (z d : Fin l → ℂ) :
    (columns l z d).det = (∏ i, ∏ j > i, (z j - z i)) * ∏ i, d i := by
  rw [matrix_form, det_mul, det_transpose, det_vandermonde, det_diagonal]

theorem invertible_basis (hz : Function.Injective z) (hd : ∀ i, d i ≠ 0) :
    (columns l z d).det ≠ 0 := by
  rw [matrix_form, det_mul, det_transpose, det_diagonal]
  exact mul_ne_zero (det_vandermonde_ne_zero_iff.mpr hz) (prod_ne_zero_iff.mpr fun i _ => hd i)

theorem recover_power (hz : Function.Injective z) (i : Fin l) (x : ℂ) :
    ∑ j, z j ^ i.val * (Lagrange.basis univ z j).eval x = x ^ i.val := by
  have h := Lagrange.eq_interpolate (s := univ) hz.injOn (f := (X : ℂ[X]) ^ i.val)
    (by rw [degree_X_pow, card_univ, Fintype.card_fin]; exact_mod_cast i.isLt)
  apply_fun (fun p : ℂ[X] => p.eval x) at h
  simpa only [Lagrange.interpolate_apply, eval_pow, eval_X, eval_finsetSum,
    eval_mul, eval_C] using h.symm

omit [Fintype κ] in
theorem factor (hz : Function.Injective z) (hd : ∀ i, d i ≠ 0) (y e : κ → ℂ) :
    columns l z d * coordinates z d y e = columns l y e := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [columns, coordinates, Matrix.of_apply]
  conv_rhs => rw [← recover_power hz i (y j), sum_mul]
  apply sum_congr rfl
  intro u _
  have hu := hd u
  field_simp

omit [Fintype κ] in
theorem coordinate_mod (z d : Fin l → ℂ) (y e : κ → ℂ) (i : Fin l) (j : κ) :
    ‖coordinates z d y e i j‖ =
    ‖e j‖ / ‖d i‖ * ((∏ r ∈ univ.erase i, ‖y j - z r‖) /
      (∏ r ∈ univ.erase i, ‖z i - z r‖)) := by
  simp only [coordinates, Matrix.of_apply, Lagrange.basis, Lagrange.basisDivisor, eval_prod,
    eval_mul, eval_C, eval_sub, eval_X, norm_mul, norm_div, norm_prod, norm_inv,
    prod_mul_distrib, prod_inv_distrib]
  rw [div_eq_mul_inv (∏ r ∈ univ.erase i, ‖y j - z r‖), mul_comm
    (∏ r ∈ univ.erase i, ‖y j - z r‖)]

omit [Fintype κ] in
theorem replace_column (hz : Function.Injective z) (hd : ∀ i, d i ≠ 0)
    (y e : κ → ℂ) (i : Fin l) (j : κ) :
    ((columns l z d).updateCol i (fun r => columns l y e r j)).det =
      coordinates z d y e i j * (columns l z d).det := by
  have he : (fun r => columns l y e r j) =
      (fun r => ∑ u, coordinates z d y e u j • columns l z d r u) := by
    funext r
    rw [← factor hz hd y e, Matrix.mul_apply]
    exact sum_congr rfl fun u _ => mul_comm _ _
  rw [he, Matrix.det_updateCol_sum, smul_eq_mul]

def Stable (z d : Fin l → ℂ) (y e : κ → ℂ) : Prop :=
  ∀ i j, ‖((columns l z d).updateCol i (fun r => columns l y e r j)).det‖ ≤
    ‖(columns l z d).det‖

omit [Fintype κ] in
theorem coordinate_le (hz : Function.Injective z) (hd : ∀ i, d i ≠ 0)
    (hs : Stable z d y e) : Entries (coordinates z d y e) 1 := by
  intro i j
  have h := hs i j
  rw [replace_column hz hd, norm_mul] at h
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr (invertible_basis hz hd))).mp
    (by simpa using h)

end MaxVol

end Directions
