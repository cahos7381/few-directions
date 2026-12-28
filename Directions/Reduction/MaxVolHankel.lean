module

public import Directions.Reduction.MaxVolInverse

/-!
# A Hankel matrix as a sum of phased bilinear Gram matrices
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

/-- Moments use an ordinary transpose. All weights may be complex. -/
def hankel (l : ℕ) (y e : κ → ℂ) : Matrix (Fin l) (Fin l) ℂ :=
  Matrix.of fun i j => ∑ u, e u * y u ^ (i.val + j.val)

def amplify (e : κ → ℂ) (u : κ) : ℂ := (Real.sqrt ‖e u‖ : ℂ)

def phases (e : κ → ℂ) (u : κ) : ℂ := e u / (‖e u‖ : ℂ)

omit [Fintype κ] in
theorem amp_mod (e : κ → ℂ) (u : κ) : ‖amplify e u‖ ^ 2 = ‖e u‖ := by
  simp [amplify, Real.sq_sqrt]

omit [Fintype κ] in
theorem amp_good (he : ∀ j, e j ≠ 0) : ∀ j, amplify e j ≠ 0 := by
  intro j h
  have hj := amp_mod e j
  rw [h, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hj
  exact (norm_pos_iff.mpr (he j)).ne hj

omit [Fintype κ] in
theorem unit_phases (he : ∀ j, e j ≠ 0) : phase (phases e) := by
  intro j
  simp only [phases, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  exact div_self (norm_ne_zero_iff.mpr (he j))

omit [Fintype κ] in
theorem phase_amp (he : ∀ j, e j ≠ 0) (j : κ) :
    amplify e j ^ 2 * phases e j = e j := by
  unfold amplify phases
  rw [← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _)]
  exact mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr (he j))

theorem representation (l : ℕ) (y : κ → ℂ) (he : ∀ j, e j ≠ 0) :
    hankel l y e = gram (columns l y (amplify e)) (phases e) := by
  ext i j
  rw [gram_apply]
  simp only [hankel, columns, Matrix.of_apply, pow_add]
  apply sum_congr rfl
  intro r _
  linear_combination - (y r ^ i.val * y r ^ j.val) * phase_amp he r

theorem modulus (z d : Fin l → ℂ) :
    ‖(columns l z (amplify d)).det‖ ^ 2 =
      (∏ i, ∏ j > i, ‖z j - z i‖ ^ 2) * ∏ i, ‖d i‖ := by
  rw [determinant, norm_mul, mul_pow]
  simp_rw [norm_prod, ← prod_pow, amp_mod]

end MaxVol

end Directions
