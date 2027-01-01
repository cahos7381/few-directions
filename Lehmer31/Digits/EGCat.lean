/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Digits.EGBox

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace MeasureGrowth

open Polynomial
open Boundary.Words
variable {q x y : ℝ} {H n i : ℕ}

namespace Alphabet
open Complex
variable {L : Type*} [Field L] [Algebra ℚ L] {a b α : L} {K m k : ℕ}

theorem inclusion (h : H≤K) : digits H q n ⊆ digits K q n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    intro x hx
    obtain ⟨i,hi,y,hy,rfl⟩ := digit_mem.mp hx
    exact digit_mem.mpr ⟨_,hi.trans_le h,_,ih hy,rfl⟩

theorem split (hx : x∈digits H q (m+n)) :
    ∃ a∈digits H q m, ∃ b∈digits H q n, x=a+q^m*b := by
  induction m generalizing x with
  | zero =>
    rw [Nat.zero_add] at hx
    exact ⟨0,mem_singleton_self _,_,hx,by simp⟩
  | succ m ih =>
    rw [Nat.succ_add] at hx
    obtain ⟨i,hi,y,hy,rfl⟩ := digit_mem.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := ih hy
    exact ⟨_,digit_mem.mpr ⟨i,hi,a,ha,rfl⟩,b,hb,by rw [pow_succ];ring⟩

theorem submultiplicative (H : ℕ) (q : ℝ) (m n : ℕ) :
    (digits H q (m+n)).card ≤ (digits H q m).card * (digits H q n).card := by
  let S := digits H q m ×ˢ digits H q n
  have hs : digits H q (m+n) ⊆ S.image (fun p => p.1+q^m*p.2) := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := split hx
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans (card_product ..).le)

theorem repeat_bound (H : ℕ) (q : ℝ) (m n : ℕ) :
    (digits H q (n*m)).card ≤ (digits H q n).card^m := by
  induction m with
  | zero => simp [digits]
  | succ m ih =>
    rw [Nat.mul_succ,pow_succ]
    exact (submultiplicative _ _ _ _).trans (Nat.mul_le_mul_right _ ih)

theorem from_multiple {M : ℝ} (hm : 0<m)
    (hn : M^(n*m) ≤ ((digits H q (n*m)).card:ℝ)) :
    M^n ≤ ((digits H q n).card:ℝ) := by
  by_contra! ht
  have hu : ((digits H q n).card:ℝ)^m < (M^n)^m :=
    pow_lt_pow_left₀ ht (by positivity) hm.ne'
  have hv : ((digits H q (n*m)).card:ℝ) ≤ ((digits H q n).card:ℝ)^m :=
    by exact_mod_cast repeat_bound H q m n
  rw [←pow_mul] at hu
  exact hu.not_ge (hn.trans hv)

end Alphabet

end MeasureGrowth


end Directions.Critical
