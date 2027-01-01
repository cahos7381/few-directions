/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Torus.ExpandDistance

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace Expand
open Real
variable {A B : Finset ℂ} {H : AddSubgroup ℂ} {r e : ℕ}
variable {ι : Type*} {v : ι → ℂ} {x t u : ℂ}

section Counting

variable [Fintype ι]

private def weight (f g : ι → Bool) :=
  ∏ i, if f i ≠ g i then (1 : ℕ) else 3

private theorem total_weight (f : ι → Bool) :
    (∑ g, weight f g) = 4^Fintype.card ι := by
  let w := fun (i : ι) (b : Bool) => if f i ≠ b then (1:ℕ) else 3
  have h (i : ι) : (∑ b, w i b) = 4 := by
    rw [Fintype.sum_bool]
    unfold w
    cases f i <;> decide
  exact (Fintype.prod_sum w).symm.trans (by simp only [h,prod_const,card_univ])

private theorem weight_le {f g : ι → Bool} (h : 32*hamming f g ≤ Fintype.card ι) :
    3^(Fintype.card ι - Fintype.card ι/32) ≤ weight f g := by
  let p := fun i => f i ≠ g i
  have hc := card_filter_add_card_filter_not (s:=univ) p
  rw [card_univ] at hc
  unfold hamming at h
  rw [weight,prod_ite,prod_const,prod_const,one_pow,one_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold p at hc
  omega

private theorem small_card {a m : ℕ} (h : a * 3^(m-m/32) ≤ 4^m) :
    a^2 ≤ 2^m := by
  apply (Nat.pow_le_pow_iff_left (by decide : 16 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3^(31*m) by positivity)
  calc
    _ ≤ (a * 3^(m-m/32))^32 := by
      rw [mul_pow, ←pow_mul a, ←pow_mul 3]
      exact Nat.mul_le_mul_left (a^32) (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ (4^m)^32 := Nat.pow_le_pow_left h _
    _ = (4^32)^m := by rw [←pow_mul, mul_comm, pow_mul]
    _ ≤ (2^16 * 3^31)^m := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [mul_pow, ←pow_mul 2 16 m, mul_comm 16 m, pow_mul 2 m 16, pow_mul 3]

/-- A Hamming ball of relative radius 1/32 contains at most the square root
of the size of the full binary cube. -/
theorem close_card (U : Finset (ι → Bool))
    (h : ∀ f ∈ U, ∀ g ∈ U, 32*hamming f g ≤ Fintype.card ι) :
    U.card^2 ≤ 2^Fintype.card ι := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨f,hf⟩
  · simp
  apply small_card
  calc
    _ = ∑ _ ∈ U, 3^(Fintype.card ι - Fintype.card ι / 32) := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ g ∈ U, weight f g := sum_le_sum (fun g hg => weight_le (h f hf g hg))
    _ ≤ ∑ g, weight f g := sum_le_sum_of_subset (subset_univ _)
    _ = _ := total_weight f

end Counting

end Expand

end ComplexGap


end Directions.Critical
