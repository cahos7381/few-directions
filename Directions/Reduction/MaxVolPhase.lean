module

public import Directions.Reduction.MaxVolRank

/-!
# Complex bilinear Gram matrices with phases of modulus one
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


def gram (U : Matrix ι κ ℂ) (w : κ → ℂ) : Matrix ι ι ℂ :=
  U * Matrix.diagonal w * Uᵀ

def phase (w : κ → ℂ) : Prop := ∀ j, ‖w j‖ = 1

omit [DecidableEq ι] [Fintype ι] in
theorem gram_apply (U : Matrix ι κ ℂ) (w : κ → ℂ) (i j : ι) :
    gram U w i j = ∑ u, U i u * w u * U j u := by
  unfold gram
  rw [Matrix.mul_apply]
  simp [Matrix.mul_diagonal]

omit [DecidableEq ι] in
theorem gram_rank (U V : Matrix ι κ ℂ) (w : κ → ℂ) :
    (gram U w - gram V w).rank ≤ 2 * (U - V).rank := by
  let D := Matrix.diagonal w
  have he : gram U w - gram V w =
      (U - V) * D * Uᵀ + V * D * (U - V)ᵀ := by
    unfold gram
    rw [transpose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub]
    unfold D
    abel
  rw [he, two_mul]
  exact (rank_plus _ _).trans (Nat.add_le_add
    ((rank_mul_le_left _ _).trans (rank_mul_le_left _ _))
    ((rank_mul_le_right _ _).trans (rank_transpose _).le))

omit [DecidableEq ι] [Fintype ι] in
theorem gram_entries {U : Matrix ι κ ℂ} {w : κ → ℂ} (hw : phase w) (hu : Entries U a)
    (ha : 0 ≤ a) : Entries (gram U w) (Fintype.card κ * a ^ 2) := by
  intro i j
  rw [gram_apply]
  apply (norm_sum_le _ _).trans
  have h (u : κ) : ‖U i u * w u * U j u‖ ≤ a ^ 2 := by
    rw [norm_mul, norm_mul, hw u, mul_one, sq]
    exact mul_le_mul (hu i u) (hu j u) (norm_nonneg _) ha
  simpa using sum_le_sum (s := univ) (fun u _ => h u)

theorem diagonal_rows {v : ι → ℂ} (hv : phase v) : Rows (Matrix.diagonal v) 1 := by
  intro i
  rw [sum_eq_single i]
  · simp [hv i]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem diagonal_mod {v : ι → ℂ} (hv : phase v) : ‖(Matrix.diagonal v).det‖ = 1 := by
  rw [det_diagonal, norm_prod]
  unfold phase at hv
  simp [hv]

end MaxVol

end Directions
