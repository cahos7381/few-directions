/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.LocalHasse

/-!
# Root estimates for a diagonal coefficient bound

If a polynomial has s distinct roots of order at least one, then the
bound ord(cᵢ) ≥ b + s − i for i ≥ s holds for every coefficient. The
possibly negative tail is useful for a primitive with denominators.
-/

@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace Directions.LocalHasse.Gauge

variable {F : Type*} [Field F] (V : Gauge F) {b : ℤ} {n : ℕ}
  {f q : F[X]} {x : F}

theorem jet_quotient (hx : V.ge 1 x)
    (h : ∀ i ≥ n+1, V.ge (b+↑(n+1)-i) (((X-C x)*q).coeff i)) :
    ∀ i ≥ n, V.ge (b+n-i) (q.coeff i) := by
  suffices ∀ d i : ℕ, q.natDegree < i+d → n ≤ i → V.ge (b+n-i) (q.coeff i) by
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
    have hu := V.ge_add (V.ge_of_le (by omega : b+n-i ≤ _) he)
      (V.ge_of_le (by omega) hv)
    simpa only [sub_add_cancel] using hu

theorem jet_factor (hx : V.ge 1 x)
    (h : ∀ i : ℕ, V.ge (b+n-i) (q.coeff i)) :
    ∀ i : ℕ, V.ge (b+↑(n+1)-i) (((X-C x)*q).coeff i) := by
  intro i
  rw [sub_mul,coeff_sub,coeff_C_mul]
  apply V.ge_sub
  · cases i with
    | zero => rw [coeff_X_mul_zero]; exact V.ge_zero _
    | succ i =>
      rw [coeff_X_mul]
      exact V.ge_of_le (by omega) (h i)
  exact V.ge_of_le (by omega) (V.ge_mul hx (h i))

theorem jet_of_roots (A : Finset F)
    (ha : ∀ x ∈ A, V.ge 1 x)
    (hr : ∀ x ∈ A, f.eval x = 0)
    (hh : ∀ i ≥ A.card, V.ge (b+A.card-i) (f.coeff i)) :
    ∀ i : ℕ, V.ge (b+A.card-i) (f.coeff i) := by
  induction A using Finset.induction_on generalizing f with
  | empty => exact fun i => hh i (by simp)
  | @insert x A hx ih =>
    have hx' := ha x (mem_insert_self ..)
    obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr (hr x (mem_insert_self ..)))
    rw [card_insert_of_notMem hx] at hh ⊢
    apply V.jet_factor hx'
    apply ih (fun z hz => ha z (mem_insert_of_mem hz)) _ (V.jet_quotient hx' hh)
    intro z hz
    have he := hr z (mem_insert_of_mem hz)
    rw [eval_mul,eval_sub,eval_X,eval_C] at he
    have hzx : z ≠ x := by rintro rfl; contradiction
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hzx)

theorem jet_of_shifted_roots (A : Finset F) (a : F)
    (ha : ∀ x ∈ A, V.ge 1 (x-a))
    (hr : ∀ x ∈ A, f.eval (x-a) = 0)
    (hh : ∀ i ≥ A.card, V.ge (b+A.card-i) (f.coeff i)) :
    ∀ i : ℕ, V.ge (b+A.card-i) (f.coeff i) := by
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
  exact V.jet_of_roots B h₁ h₂ hh

/-- The first s coefficients gain one order even when the high tail
of the test function has a denominator of order L. -/
theorem jet_gain (A : Finset F) (a : F) (P Q U : F[X]) (L : ℕ)
    (ha : ∀ x ∈ A, V.ge 1 (x-a))
    (hr : ∀ x ∈ A, Q.eval x = U.eval x)
    (hzero : ∀ i < A.card+L, (taylor a (P-U)).coeff i = 0)
    (hhigh : ∀ i ≥ A.card+L, V.ge (-(L:ℤ)) ((taylor a (P-U)).coeff i))
    (hb : b ≤ 0) (hbound : ∀ i, V.ge b ((taylor a (P-Q)).coeff i)) :
    V.low (b+1) (taylor a (P-Q)) A.card := by
  let W := taylor a (P-Q) - taylor a (P-U)
  have h₁ : ∀ x ∈ A, W.eval (x-a) = 0 := by
    intro x hx
    unfold W
    rw [eval_sub,taylor_eval_sub,taylor_eval_sub,eval_sub,eval_sub,
      hr _ hx,sub_self]
  have h₂ : ∀ i ≥ A.card, V.ge (b+A.card-i) (W.coeff i) := by
    intro i hi
    unfold W
    rw [coeff_sub]
    apply V.ge_sub (V.ge_of_le (by omega) (hbound _))
    by_cases hj : i < A.card+L
    · rw [hzero i hj]
      exact V.ge_zero _
    exact V.ge_of_le (by omega) (hhigh i (by omega))
  intro i hi
  have he := V.jet_of_shifted_roots A a ha h₁ h₂ i
  unfold W at he
  rw [coeff_sub,hzero i (by omega),sub_zero] at he
  exact V.ge_of_le (by omega) he

end Directions.LocalHasse.Gauge
