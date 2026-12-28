module

public import Directions.Reduction.MaxVolMixed

/-!
# Explicit pole removal for a matrix with residue of bounded rank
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


theorem scaled {R : Type*} [CommRing R] (A B : Matrix ι ι R) (s : Finset ι) (c : R) :
    (mix (c • A) B s).det = c ^ s.card * (mix A B s).det := by
  let d := s.piecewise (fun _ => c) (fun _ => (1 : R))
  have he : mix (c • A) B s = Matrix.of (fun i j => d i * mix A B s i j) := by
    ext i j
    by_cases hi : i ∈ s <;> simp [mix, d, Finset.piecewise, hi]
  have hp : (∏ i, d i) = c ^ s.card := by
    unfold d
    rw [prod_piecewise]
    simp
  rw [he, det_mul_column, hp]

def regularized (A B : Matrix ι ι ℂ) (k : ℕ) (t : ℂ) : ℂ :=
  ∑ s : Finset ι, t ^ (k - s.card) * (mix A B s).det

theorem remove_pole (hA : A.rank ≤ k) (B : Matrix ι ι ℂ) {t : ℂ} (ht : t ≠ 0) :
    t ^ k * (t⁻¹ • A + B).det = regularized A B k t := by
  rw [expand, mul_sum]
  unfold regularized
  apply sum_congr rfl
  intro s _
  rw [scaled, ← mul_assoc]
  by_cases hs : s.card ≤ k
  · rw [inv_pow, ← pow_sub₀ _ ht hs]
  · rw [vanish (lt_of_le_of_lt hA (lt_of_not_ge hs)) B, mul_zero, mul_zero]

end MaxVol

end Directions
