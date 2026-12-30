/- Few Directions Project. Apache-2.0. -/
module

public import Directions.LocalOrder

/-!
# Roots in one open unit disk

If all coefficients of index at least s have order at least b
and there are s distinct roots of positive order, the i-th
coefficient has order at least b + max(s-i,0).
-/

@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace Directions.LocalHasse.Gauge

variable {F : Type*} [Field F] (V : Gauge F) {b : ℤ} {n : ℕ}
  {f q : F[X]} {x : F}

theorem quotient_high (hx : V.ge 1 x)
    (h : ∀ i ≥ n+1, V.ge b (((X-C x)*q).coeff i)) :
    ∀ i ≥ n, V.ge b (q.coeff i) := by
  suffices ∀ d i : ℕ, q.natDegree < i+d → n ≤ i → V.ge b (q.coeff i) by
    exact fun i hi => this (q.natDegree+1) i (by omega) hi
  intro d
  induction d with
  | zero =>
    intro i hi _
    rw [coeff_eq_zero_of_natDegree_lt (show q.natDegree < i by omega)]
    exact V.ge_zero _
  | succ d ih =>
    intro i hi hn
    have he := h (i+1) (by omega)
    rw [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul] at he
    have hv := V.ge_mul hx (ih (i+1) (by omega) (by omega))
    simpa only [sub_add_cancel] using V.ge_add he (V.ge_of_le (by omega : b ≤ 1+b) hv)

theorem factor_order (hx : V.ge 1 x)
    (h : ∀ i : ℕ, V.ge (b+((n-i : ℕ):ℤ)) (q.coeff i)) :
    ∀ i : ℕ, V.ge (b+((n+1-i : ℕ):ℤ)) (((X-C x)*q).coeff i) := by
  intro i
  rw [sub_mul,coeff_sub,coeff_C_mul]
  apply V.ge_sub
  · cases i with
    | zero => rw [coeff_X_mul_zero]; exact V.ge_zero _
    | succ i =>
      rw [coeff_X_mul]
      exact V.ge_of_le (by omega) (h i)
  exact V.ge_of_le (by omega) (V.ge_mul hx (h i))

theorem coeff_of_roots (A : Finset F)
    (ha : ∀ x ∈ A, V.ge 1 x)
    (hr : ∀ x ∈ A, f.eval x = 0)
    (hh : ∀ i ≥ A.card, V.ge b (f.coeff i)) :
    ∀ i : ℕ, V.ge (b+((A.card-i : ℕ):ℤ)) (f.coeff i) := by
  induction A using Finset.induction_on generalizing f with
  | empty =>
    intro i
    simpa using hh i (by simp)
  | @insert x A hx ih =>
    have hx' := ha x (mem_insert_self ..)
    obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr (hr x (mem_insert_self ..)))
    rw [card_insert_of_notMem hx] at hh ⊢
    apply V.factor_order hx'
    apply ih (fun z hz => ha z (mem_insert_of_mem hz)) _ (V.quotient_high hx' hh)
    intro z hz
    have he := hr z (mem_insert_of_mem hz)
    rw [eval_mul,eval_sub,eval_X,eval_C] at he
    have hzx : z ≠ x := by rintro rfl; contradiction
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hzx)

theorem coeff_of_shifted_roots (A : Finset F) (a : F)
    (ha : ∀ x ∈ A, V.ge 1 (x-a))
    (hr : ∀ x ∈ A, f.eval (x-a) = 0)
    (hh : ∀ i ≥ A.card, V.ge b (f.coeff i)) :
    ∀ i : ℕ, V.ge (b+((A.card-i : ℕ):ℤ)) (f.coeff i) := by
  let B := A.image (fun x => x-a)
  have he : B.card = A.card := card_image_of_injective _ (by intro u v e; exact sub_left_inj.mp e)
  have h₁ : ∀ x ∈ B, V.ge 1 x := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact ha y hy
  have h₂ : ∀ x ∈ B, f.eval x = 0 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hr y hy
  rw [← he] at hh ⊢
  exact V.coeff_of_roots B h₁ h₂ hh

end Directions.LocalHasse.Gauge
