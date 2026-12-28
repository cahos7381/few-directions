module

public import Directions.Reduction.MaxVolNorm

/-!
# A finite low rank upper bound and robustness near diagonal phases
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


theorem large_changes (hA : Rows A a) (hB : Rows B b) (h : A.rank ≤ k)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ‖(A + B).det‖ ≤ 2 ^ Fintype.card ι * (a ^ k * b ^ Fintype.card ι) := by
  rw [expand]
  apply (norm_sum_le _ _).trans
  have hl (s : Finset ι) :
      ‖(mix A B s).det‖ ≤ a ^ k * b ^ Fintype.card ι := by
    by_cases hs : s.card ≤ k
    · exact (mix_bound hA hB s).trans (mul_le_mul
        (pow_le_pow_right₀ ha hs) (pow_le_pow_right₀ hb (Nat.sub_le _ _))
        (by positivity) (by positivity))
    · rw [vanish (lt_of_le_of_lt h (lt_of_not_ge hs)) B, norm_zero]
      positivity
  simpa using sum_le_sum (s := univ) (fun s _ => hl s)

theorem small_changes (hA : Rows A a) (hB : Rows B 1) :
    ‖(A + B).det - B.det‖ ≤ (a + 1) ^ Fintype.card ι - 1 := by
  let F (s : Finset ι) := (mix A B s).det
  have h : (A + B).det - B.det = ∑ s ∈ univ.erase ∅, F s := by
    rw [sub_eq_iff_eq_add, expand]
    have hs := sum_erase_add univ F (mem_univ (∅ : Finset ι))
    simpa only [F, mix_zero] using hs.symm
  rw [h]
  apply (norm_sum_le _ _).trans
  have h' : (∑ s ∈ univ.erase (∅ : Finset ι), a ^ s.card) = (a + 1) ^ Fintype.card ι - 1 := by
    rw [eq_sub_iff_add_eq, ← Fintype.sum_pow_mul_eq_add_pow ι]
    simpa only [card_empty, pow_zero, one_pow, mul_one] using
      sum_erase_add univ (fun s : Finset ι => a ^ s.card) (mem_univ ∅)
  rw [← h']
  exact sum_le_sum fun s _ => by simpa only [one_pow, mul_one, F] using mix_bound hA hB s

theorem geometric (ha : 0 ≤ a) (ha' : a ≤ 1) (hc : (k : ℝ) * a ≤ 1 / 3) :
    (a + 1) ^ k ≤ 3 / 2 := by
  have hv := one_add_mul_le_pow (show -2 ≤ -a by linarith) k
  have h : 2 / 3 ≤ (1 + -a) ^ k := by linarith
  have hh : (a + 1) ^ k * (1 + -a) ^ k ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg a])
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (a + 1) ^ k), hh]

theorem floor (hA : Rows A a) (hB : Rows B 1) (h : ‖B.det‖ = 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hc : Fintype.card ι * a ≤ 1 / 3) :
    1 / 2 ≤ ‖(A + B).det‖ := by
  have hv := small_changes hA hB
  linarith only [h, hv, geometric ha ha' hc, norm_sub_norm_le B.det (A + B).det,
    norm_sub_rev B.det (A + B).det]

end MaxVol

end Directions
