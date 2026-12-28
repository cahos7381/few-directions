module

public import Directions.Reduction.MaxVolTrim

/-!
# Transport through the chosen square submatrix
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


def push (A B : Matrix ι ι ℂ) := A * B * Aᵀ

omit [DecidableEq ι] [Fintype ι] [Fintype τ] in
theorem product_entries {L : Matrix ι κ ℂ} {R : Matrix κ τ ℂ}
    (hl : Entries L a) (hr : Entries R b) (ha : 0 ≤ a) :
    Entries (L * R) (Fintype.card κ * (a * b)) := by
  intro i j
  rw [Matrix.mul_apply]
  apply (norm_sum_le _ _).trans
  have he (u : κ) : ‖L i u * R u j‖ ≤ a * b := by
    rw [norm_mul]
    exact mul_le_mul (hl i u) (hr u j) (norm_nonneg _) ha
  simpa using sum_le_sum (s := univ) (fun u _ => he u)

omit [DecidableEq ι] in
theorem push_entries (hA : Entries A a) (hB : Entries B b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Entries (push A B) ((Fintype.card ι * a) ^ 2 * b) := by
  have ht : Entries Aᵀ a := fun i j => hA j i
  unfold push
  convert product_entries (product_entries hA hB ha) ht (by positivity) using 1
  ring

omit [DecidableEq ι] in
theorem push_rank (A B : Matrix ι ι ℂ) : (push A B).rank ≤ B.rank :=
  (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem push_det (A B : Matrix ι ι ℂ) :
    ‖(push A B).det‖ = ‖A.det‖ ^ 2 * ‖B.det‖ := by
  rw [push, det_mul, det_mul, det_transpose, norm_mul, norm_mul]
  ring

omit [DecidableEq ι] in
theorem push_add (A B C : Matrix ι ι ℂ) : push A (B + C) = push A B + push A C := by
  simp only [push, Matrix.mul_add, Matrix.add_mul]

theorem push_cancel (hA : A.det ≠ 0) (B : Matrix ι ι ℂ) :
    push A (push A⁻¹ B) = B := by
  have hu := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)
  unfold push
  rw [← Matrix.mul_assoc A, ← Matrix.mul_assoc A, hu, Matrix.one_mul, Matrix.mul_assoc,
    ← transpose_mul, hu, transpose_one, Matrix.mul_one]

omit [DecidableEq ι] in
theorem push_gram (A : Matrix ι ι ℂ) (U : Matrix ι κ ℂ) (w : κ → ℂ) :
    push A (gram U w) = gram (A * U) w := by
  simp only [gram, push, transpose_mul, Matrix.mul_assoc]

theorem blocks (A : Matrix ι ι ℂ) (U : Matrix ι κ ℂ) (v : ι → ℂ) (w : κ → ℂ) :
    push A (diagonal v + gram U w) = gram A v + gram (A * U) w := by
  rw [push_add, push_gram]
  congr 1
  ext i j
  rw [gram_apply, push, Matrix.mul_apply]
  simp [Matrix.mul_diagonal]

end MaxVol

end Directions
