/- Few Directions Project. Apache-2.0. -/
module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Tactic.Linarith

/-!
# Elementary integer-valued non-Archimedean gauges

The value at zero is unused. All actual comparisons use 'ge', which treats
zero as having infinite order.
-/

@[expose] public section
noncomputable section

namespace Directions.LocalHasse

structure Gauge (F : Type*) [Field F] where
  ord : F → ℤ
  mul : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → ord (x*y) = ord x + ord y
  add : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ord x) (ord y) ≤ ord (x+y)

namespace Gauge

variable {F : Type*} [Field F] (V : Gauge F) {x y : F} {i j : ℤ}

def ge (i : ℤ) (x : F) : Prop := x = 0 ∨ i ≤ V.ord x

theorem ord_one : V.ord 1 = 0 := by
  have h := V.mul one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

theorem ord_neg (x : F) : V.ord (-x) = V.ord x := by
  by_cases hx : x = 0
  · rw [hx,neg_zero]
  have h := V.mul (neg_ne_zero.mpr hx) (neg_ne_zero.mpr hx)
  rw [neg_mul_neg,V.mul hx hx] at h
  omega

theorem ge_zero (i : ℤ) : V.ge i 0 := Or.inl rfl

theorem ge_self (x : F) : V.ge (V.ord x) x := Or.inr le_rfl

theorem ge_of_le (hij : i ≤ j) (hx : V.ge j x) : V.ge i x :=
  hx.imp_right (hij.trans ·)

theorem le_ord (hx : V.ge i x) (h : x ≠ 0) : i ≤ V.ord x := hx.resolve_left h

theorem ge_add (hx : V.ge i x) (hy : V.ge i y) : V.ge i (x+y) := by
  rcases hx with rfl | hx
  · rwa [zero_add]
  rcases hy with rfl | hy
  · rw [add_zero]
    exact Or.inr hx
  by_cases h : x+y = 0
  · exact Or.inl h
  by_cases hx' : x = 0
  · rw [hx',zero_add]
    exact Or.inr hy
  by_cases hy' : y = 0
  · rw [hy',add_zero]
    exact Or.inr hx
  exact Or.inr ((le_min hx hy).trans (V.add hx' hy' h))

theorem ge_neg (hx : V.ge i x) : V.ge i (-x) :=
  hx.imp neg_eq_zero.mpr (by rw [V.ord_neg]; exact id)

theorem ge_sub (hx : V.ge i x) (hy : V.ge i y) : V.ge i (x-y) := by
  rw [sub_eq_add_neg]
  exact V.ge_add hx (V.ge_neg hy)

theorem ge_mul (hx : V.ge i x) (hy : V.ge j y) : V.ge (i+j) (x*y) := by
  by_cases hx' : x = 0
  · rw [hx',zero_mul]
    exact V.ge_zero _
  by_cases hy' : y = 0
  · rw [hy',mul_zero]
    exact V.ge_zero _
  right
  rw [V.mul hx' hy']
  exact add_le_add (V.le_ord hx hx') (V.le_ord hy hy')

theorem ge_unit_mul_iff (hx : x ≠ 0) (h : V.ord x = 0) : V.ge i (x*y) ↔ V.ge i y := by
  by_cases hy : y = 0
  · rw [hy,mul_zero]
  simp only [ge,mul_ne_zero hx hy,hy,false_or,V.mul hx hy,h,zero_add]

theorem ge_natCast (i : ℕ) : V.ge 0 (i : F) := by
  induction i with
  | zero => rw [Nat.cast_zero]; exact V.ge_zero _
  | succ i ih =>
    rw [Nat.cast_succ]
    exact V.ge_add ih (Or.inr V.ord_one.ge)

theorem ge_pow (hx : V.ge 0 x) (n : ℕ) : V.ge 0 (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Or.inr V.ord_one.ge
  | succ n ih => rw [pow_succ]; exact V.ge_mul ih hx

theorem ge_sum {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ t ∈ s, V.ge i (f t)) :
    V.ge i (∑ t ∈ s, f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact V.ge_zero _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact V.ge_add (h _ (Finset.mem_insert_self ..))
      (ih fun x hx => h _ (Finset.mem_insert_of_mem hx))

end Gauge
end Directions.LocalHasse

