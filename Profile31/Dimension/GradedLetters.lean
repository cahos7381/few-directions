/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Algebraic.CGAlgScale
public import Profile31.Orders.CGDimension

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace Graded
open Algebraic
variable {P Q : Finset ℂ} {x y u : ℂ} {a b L : ℕ}

/-- The letters from P and their dilates by nonnegative monomials up to degree n
in each coordinate. No independence hypothesis on q is needed. -/
def letters (q : Fin d → ℂ) (P : Finset ℂ) (n : ℕ) : Finset ℂ :=
  ((univ : Finset (Fin d → Fin (n+1))) ×ˢ P).image fun a => Dimension.word q a.1 * a.2

theorem letters_card (q : Fin d → ℂ) (P : Finset ℂ) (n : ℕ) :
    (letters q P n).card ≤ (n+1)^d * P.card := by
  apply card_image_le.trans
  simp

theorem mem_letters :
    x ∈ letters q P n ↔ ∃ r : Fin d → ℕ, (∀ i, r i ≤ n) ∧
      ∃ p ∈ P, x = (∏ i, q i ^ r i)*p := by
  constructor
  · intro h
    obtain ⟨⟨a, u⟩, ha, rfl⟩ := mem_image.mp h
    exact ⟨fun i => a i, fun i => Nat.le_of_lt_succ (a i).isLt, u, (mem_product.mp ha).2, rfl⟩
  · rintro ⟨r, hr, p, hp, rfl⟩
    let a : Fin d → Fin (n+1) := fun i => ⟨r i, Nat.lt_succ_of_le (hr i)⟩
    exact mem_image.mpr ⟨(a, p), mem_product.mpr ⟨mem_univ a, hp⟩, rfl⟩

theorem letters_mono (h : n ≤ m) : letters q P n ⊆ letters q P m := by
  intro u hu
  obtain ⟨r, hr, t⟩ := mem_letters.mp hu
  exact mem_letters.mpr ⟨r, fun i => (hr i).trans h, t⟩

theorem seed (q : Fin d → ℂ) (n : ℕ) (hx : x ∈ P) : x ∈ letters q P n :=
  mem_letters.mpr ⟨fun _ => 0, fun _ => Nat.zero_le _, x, hx, by simp⟩

theorem unit (q : Fin d → ℂ) (i : Fin d) : q i ∈ letters q {1} 1 := by
  refine mem_letters.mpr ⟨fun j => if i = j then 1 else 0, ?_, 1, mem_singleton_self _, ?_⟩
  · intro j
    by_cases h : i = j <;> simp [h]
  rw [mul_one, prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem letters_mul (hx : x ∈ letters q {1} n) (hy : y ∈ letters q P m) :
    x*y ∈ letters q P (n+m) := by
  obtain ⟨r, hr, p, hp, rfl⟩ := mem_letters.mp hx
  obtain ⟨s, hs, b, hb, rfl⟩ := mem_letters.mp hy
  rw [mem_singleton.mp hp, mul_one]
  exact mem_letters.mpr ⟨fun i => r i+s i, fun i => Nat.add_le_add (hr i) (hs i),
    b, hb, by simp [pow_add, prod_mul_distrib, mul_assoc]⟩

theorem push (h : Word P x n) (ha : ∀ p ∈ P, Word Q (u*p) m) : Word Q (u*x) (n*m) := by
  induction h with
  | atom hx => rw [one_mul]; exact ha _ hx
  | zero => rw [zero_mul, mul_zero]; exact .zero
  | add _ _ ih jh => rw [add_mul, mul_add]; exact ih.add jh
  | neg _ ih => rw [mul_neg]; exact ih.neg
  | weaken _ h ih => exact ih.weaken (Nat.mul_le_mul_right _ h)

theorem widen (h : Word P x n) (ha : P ⊆ Q) : Word Q x n := by
  simpa using push (u:=1) (m:=1) h (Q:=Q) (fun p hp => by
    rw [one_mul]; exact .atom (ha hp))

theorem multiply (hx : Word (letters q {1} a) x n)
    (hy : Word (letters q P b) y m) : Word (letters q P (a+b)) (x*y) (m*n) := by
  apply push hy
  intro p hp
  rw [mul_comm]
  simpa using push (u:=p) (m:=1) (Q:=letters q P (a+b)) hx (fun u hu => by
    rw [mul_comm]; exact .atom (letters_mul hu hp))

end Graded

end ComplexGap


end Directions.Critical
