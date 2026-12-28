module

public import Mathlib.LinearAlgebra.Lagrange

/-!
# Vanishing of weighted power sums

The interpolation and annihilation steps needed for the two shortest
recurrences of Wang, arXiv:2612.06900, Section 2. We only need those
recurrences in a range with one extra zero.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Moments

variable {α K : Type*} [Field K]
variable {f w : α → K} {S : Finset α}

def seq (S : Finset α) (f w : α → K) (i : ℕ) := ∑ x ∈ S, w x * f x ^ i

/-- The weight vanishes against all functions of f if it vanishes
against the first |T| powers and all its nodes belong to T. -/
theorem all_functions (T : Finset K)
    (ht : ∀ x ∈ S, w x ≠ 0 → f x ∈ T) (h : ∀ i < T.card, seq S f w i = 0)
    (g : K → K) : ∑ x ∈ S, w x * g (f x) = 0 := by
  classical
  induction T using Finset.induction_on generalizing w g with
  | empty =>
    exact sum_eq_zero fun x hx => mul_eq_zero.mpr (Or.inl (by_contra fun hw =>
      notMem_empty _ (ht x hx hw)))
  | @insert c T hc ih =>
    let v (x : α) := w x * (f x - c)
    have hv (x : α) (hx : x ∈ S) (hn : v x ≠ 0) : f x ∈ T := by
      have hw : w x ≠ 0 := fun he => hn (by simp [v, he])
      exact (mem_insert.mp (ht x hx hw)).resolve_left (fun he => hn (by simp [v, he]))
    rw [card_insert_of_notMem hc] at h
    have hz (i : ℕ) (hi : i < T.card) : seq S f v i = 0 := by
      calc
        _ = seq S f w (i+1) - c * seq S f w i := by
          simp only [seq, mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun x _ => ?_
          unfold v
          rw [pow_succ]
          ring
        _ = 0 := by rw [h _ (by omega), h i (by omega)]; ring
    have h0 : ∑ x ∈ S, w x = 0 := by simpa [seq] using h 0 (by omega)
    let G (z : K) := (g z - g c) / (z - c)
    calc
      _ = (∑ x ∈ S, v x * G (f x)) + (∑ x ∈ S, w x) * g c := by
        rw [sum_mul, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        by_cases he : f x = c
        · simp [v, he]
        unfold v G
        rw [mul_assoc, mul_div_cancel₀ _ (sub_ne_zero.mpr he)]
        ring
      _ = 0 := by rw [ih hv hz G, h0]; ring

theorem propagate (T : Finset K)
    (ht : ∀ x ∈ S, w x ≠ 0 → f x ∈ T) (h : ∀ i < T.card, seq S f w i = 0)
    (i : ℕ) : seq S f w i = 0 :=
  all_functions T ht h (· ^ i)

theorem isolate {x : α} (hx : x ∈ S) (hu : ∀ y ∈ S, f y = f x → y = x)
    (h : ∀ i, seq S f w i = 0) : w x = 0 := by
  classical
  have he := all_functions (f := f) (S.image f) (fun _ hy _ => mem_image_of_mem f hy)
    (fun i _ => h i) (fun z => if z = f x then 1 else 0)
  rw [sum_eq_single_of_mem x hx] at he
  · simpa using he
  intro y hy hn
  simp [show f y ≠ f x from fun he => hn (hu _ hy he)]

variable [DecidableEq α]

def weight (S : Finset α) (f : α → K) (x : α) :=
  (∏ y ∈ S.erase x, (f x - f y))⁻¹

theorem weight_ne (hf : Function.Injective f) (x : α) : weight S f x ≠ 0 :=
  inv_ne_zero (prod_ne_zero_iff.mpr fun _ h => sub_ne_zero.mpr
    (hf.ne (mem_erase.mp h).1.symm))

open Polynomial in
theorem initial (hf : Function.Injective f) {i : ℕ} (hi : i + 1 < S.card) :
    seq S f (weight S f) i = 0 := by
  have he := Lagrange.coeff_eq_sum (s := S) (P := X ^ i) hf.injOn
    (by rw [degree_X_pow]; exact_mod_cast (show i < S.card by omega))
  rw [coeff_X_pow, ite_eq_right (show S.card - 1 ≠ i by omega)] at he
  refine Eq.trans ?_ he.symm
  refine sum_congr rfl fun x _ => ?_
  rw [eval_X_pow, div_eq_mul_inv, mul_comm]
  rfl

end Moments

end Directions
