module

public import Directions.Reduction.MaxVolPhase

/-!
# Deleting exceptional rows and columns restores a large determinant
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


def trim (U : Matrix ι κ ℂ) (s : Finset ι) (t : Finset κ) : Matrix ι κ ℂ :=
  Matrix.of fun i j => if i ∈ s ∨ j ∈ t then 0 else U i j

def correction (U : Matrix ι κ ℂ) (w : κ → ℂ) (s : Finset ι) (t : Finset κ) :=
  gram (trim U s t) w - gram U w

omit [Fintype ι] [Fintype κ] in
theorem trimmed_entries {U : Matrix ι κ ℂ} {s : Finset ι} {t : Finset κ}
    (h : ∀ i ∉ s, ∀ j ∉ t, ‖U i j‖ ≤ a) (ha : 0 ≤ a) :
    Entries (trim U s t) a := by
  intro i j
  by_cases hj : i ∈ s ∨ j ∈ t
  · simpa [trim, hj] using ha
  · simpa [trim, hj] using h i (not_or.mp hj).1 j (not_or.mp hj).2

theorem correction_rank (U : Matrix ι κ ℂ) (w : κ → ℂ) (s : Finset ι) (t : Finset κ) :
    (correction U w s t).rank ≤ 2 * (s.card + t.card) := by
  apply (gram_rank _ _ _).trans
  refine Nat.mul_le_mul_left _ (cross_rank _ s t ?_)
  intro i hi j hj
  simp [trim, hi, hj]

omit [Fintype ι] in
theorem correction_entries {U : Matrix ι κ ℂ} {w : κ → ℂ} (hw : phase w)
    (hu : Entries U 1) (s : Finset ι) (t : Finset κ) :
    Entries (correction U w s t) (2 * Fintype.card κ) := by
  have hv : Entries (trim U s t) 1 :=
    trimmed_entries (fun i _ j _ => hu i j) zero_le_one
  intro i j
  rw [correction, Matrix.sub_apply]
  apply (norm_sub_le _ _).trans
  linarith only [gram_entries hw hu zero_le_one i j, gram_entries hw hv zero_le_one i j]

theorem restored {U : Matrix ι κ ℂ} {v : ι → ℂ} {w : κ → ℂ}
    (hv : phase v) (hw : phase w) {s : Finset ι} {t : Finset κ}
    (h : ∀ i ∉ s, ∀ j ∉ t, ‖U i j‖ ≤ ε) (he : 0 ≤ ε)
    (h₁ : Fintype.card ι * (Fintype.card κ * ε ^ 2) ≤ 1)
    (h₂ : Fintype.card ι * (Fintype.card ι * (Fintype.card κ * ε ^ 2)) ≤ 1 / 3) :
    1 / 2 ≤ ‖(diagonal v + gram U w + correction U w s t).det‖ := by
  rw [correction, add_assoc, add_sub_cancel, add_comm]
  exact floor (row_bound (gram_entries hw (trimmed_entries h he) he))
    (diagonal_rows hv) (diagonal_mod hv) (by positivity) h₁ h₂

end MaxVol

end Directions
