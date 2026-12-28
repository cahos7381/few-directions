module

public import Directions.Occupancy.Hull

/-!
# Uniqueness of the unit circle through any five of its points

The restriction of a quadratic to the circle, multiplied by 4z², agrees with
a complex polynomial of degree at most four. No general-position hypothesis
is needed for this argument.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Polynomial

def circlePoly (a b c d e f : ℝ) : ℂ[X] :=
  C (a - c - b * I : ℂ) * X ^ 4 + C (2 * (d - e * I) : ℂ) * X ^ 3 +
  C (2 * (a + c + 2 * f) : ℂ) * X ^ 2 + C (2 * (d + e * I) : ℂ) * X ^ 1 +
  C (a - c + b * I : ℂ)

theorem circlePoly_degree (a b c d e f : ℝ) : (circlePoly a b c d e f).natDegree ≤ 4 := by
  unfold circlePoly
  repeat' apply natDegree_add_le_of_degree_le
  all_goals first
    | exact (natDegree_C_mul_X_pow_le _ _).trans (by decide)
    | simp only [natDegree_C, Nat.zero_le]

theorem circlePoly_eval {z : ℂ} (hu : ‖z‖ = 1) (a b c d e f : ℝ) :
    eval z (circlePoly a b c d e f) =
      4 * z ^ 2 * ↑(a * z.re ^ 2 + b * z.re * z.im + c * z.im ^ 2 + d * z.re + e * z.im + f) := by
  have hr : (2 * z * z.re : ℂ) = z ^ 2 + 1 := by
    have h1 := add_conj z
    push_cast at h1
    linear_combination unit_conj hu - z * h1
  have hi : (2 * z * z.im : ℂ) = I * (1 - z ^ 2) := by
    have h2 := sub_conj z
    push_cast at h2
    linear_combination I * z * h2 + I * unit_conj hu + 2 * z * z.im * I_sq
  symm
  calc
    _ = a * (2 * z * z.re) ^ 2 + b * (2 * z * z.re) * (2 * z * z.im) +
        c * (2 * z * z.im) ^ 2 + 2 * z * d * (2 * z * z.re) +
        2 * z * e * (2 * z * z.im) + 4 * z ^ 2 * f := by
          push_cast
          ring
    _ = _ := by
      rw [hr, hi, mul_pow I, I_sq]
      simp only [circlePoly, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      ring

theorem circle_unique {S : Finset ℂ} (hS : 5 ≤ S.card) (hu : ∀ z ∈ S, ‖z‖ = 1)
    {a b c d e f : ℝ}
    (hv : ∀ z ∈ S, a * z.re ^ 2 + b * z.re * z.im + c * z.im ^ 2 +
      d * z.re + e * z.im + f = 0) :
    a = c ∧ b = 0 ∧ d = 0 ∧ e = 0 ∧ f = -a := by
  have he : circlePoly a b c d e f = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S _
      (lt_of_le_of_lt (circlePoly_degree ..) hS)
    intro z hz
    rw [circlePoly_eval (hu z hz), hv z hz, ofReal_zero, mul_zero]
  have h4 := congrArg (fun p : ℂ[X] => p.coeff 4) he
  have h3 := congrArg (fun p : ℂ[X] => p.coeff 3) he
  have h2 := congrArg (fun p : ℂ[X] => p.coeff 2) he
  simp only [circlePoly, coeff_add, coeff_C_mul_X_pow, coeff_C, coeff_zero] at h4 h3 h2
  norm_num at h4 h3 h2
  have h4r := congrArg Complex.re h4
  have h4i := congrArg Complex.im h4
  have h3r := congrArg Complex.re h3
  have h3i := congrArg Complex.im h3
  have h2r := congrArg Complex.re h2
  simp at h4r h4i h3r h3i h2r
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem not_onConic_of_five {S P : Finset ℂ} (hS : 5 ≤ S.card) (hu : ∀ z ∈ S, ‖z‖ = 1)
    (hs : S ⊆ P) (hp : 0 ∈ P) : ¬OnConic P := by
  rintro ⟨a, b, c, d, e, f, hn, hv⟩
  have hf : f = 0 := by simpa using hv 0 hp
  obtain ⟨rfl, rfl, rfl, rfl, hfa⟩ := circle_unique hS hu (fun z hz => hv z (hs hz))
  simp_all

theorem not_onConic_model {h : ℕ} (hh : 3 ≤ h) (ho : Odd h) : ¬OnConic (model h) := by
  have h0 : 0 < h := by omega
  exact not_onConic_of_five (S := rim h) (by rw [card_rim h0 ho]; omega)
    (fun _ => rim_unit h0) (subset_insert _ _) (mem_insert_self ..)

end Directions
