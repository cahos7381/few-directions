module

public import Directions.Reduction.MaxVolTransport

/-!
# Two-sided determinantal bounds under a fixed budget of rank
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


theorem baseline {U : Matrix ι κ ℂ} {v : ι → ℂ} {w : κ → ℂ}
    (hv : phase v) (hw : phase w) (hu : Entries U 1) :
    Rows (diagonal v + gram U w) (1 + Fintype.card ι * (Fintype.card κ : ℝ)) := by
  intro i
  have ht := row_bound (gram_entries hw hu zero_le_one) i
  have hl := diagonal_rows hv i
  simp only [one_pow, mul_one] at ht
  have hs : (∑ j, ‖(diagonal v + gram U w) i j‖) ≤
      ∑ j, (‖diagonal v i j‖ + ‖gram U w i j‖) :=
    sum_le_sum fun _ _ => norm_add_le _ _
  rw [sum_add_distrib] at hs
  exact hs.trans (add_le_add hl ht)

theorem best_lower {U : Matrix ι κ ℂ} {v : ι → ℂ} {w : κ → ℂ}
    (hv : phase v) (hw : phase w) (hu : Entries U 1)
    (hA : Entries A a) (ha : 0 ≤ a) {s : Finset ι} {t : Finset κ}
    (h : ∀ i ∉ s, ∀ j ∉ t, ‖U i j‖ ≤ ε) (he : 0 ≤ ε)
    (h₁ : Fintype.card ι * (Fintype.card κ * ε ^ 2) ≤ 1)
    (h₂ : Fintype.card ι * (Fintype.card ι * (Fintype.card κ * ε ^ 2)) ≤ 1 / 3) :
    ∃ Z : Matrix ι ι ℂ, Z.rank ≤ 2 * (s.card + t.card) ∧
      Entries Z ((Fintype.card ι * a) ^ 2 * (2 * Fintype.card κ)) ∧
      ‖A.det‖ ^ 2 / 2 ≤ ‖(gram A v + gram (A * U) w + Z).det‖ := by
  refine ⟨push A (correction U w s t),
    (push_rank _ _).trans (correction_rank U w s t),
    push_entries hA (correction_entries hw hu s t) ha (by positivity), ?_⟩
  rw [← blocks, ← push_add, push_det, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (restored hv hw h he h₁ h₂) (sq_nonneg _)

theorem best_upper {U : Matrix ι κ ℂ} {v : ι → ℂ} {w : κ → ℂ}
    (hv : phase v) (hw : phase w) (hu : Entries U 1) (hi : A.det ≠ 0)
    (hA : Entries A⁻¹ a) (ha : 0 ≤ a) (hZ : Entries B b) (hb : 0 ≤ b)
    (hk : B.rank ≤ k) :
    ‖(gram A v + gram (A * U) w + B).det‖ ≤
      ‖A.det‖ ^ 2 * (2 ^ Fintype.card ι *
        ((1 + Fintype.card ι * ((Fintype.card ι * a) ^ 2 * b)) ^ k *
        (1 + Fintype.card ι * (Fintype.card κ : ℝ)) ^ Fintype.card ι)) := by
  have hz := row_bound (push_entries hA hZ ha hb)
  have hz' : Rows (push A⁻¹ B) (1 + Fintype.card ι * ((Fintype.card ι * a) ^ 2 * b)) :=
    fun i => (hz i).trans (le_add_of_nonneg_left zero_le_one)
  rw [← blocks, ← push_cancel hi B, ← push_add, push_det, add_comm (diagonal v + gram U w)]
  exact mul_le_mul_of_nonneg_left
    (large_changes hz' (baseline hv hw hu) ((push_rank _ _).trans hk)
      (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))
    (sq_nonneg _)

end MaxVol

end Directions
