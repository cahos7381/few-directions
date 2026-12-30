module

public import Addenda.Limits.PackDigits

/-!
# Reading the same exponent list over the naturals and the complex numbers
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical
open Trim LinearBound

namespace Triple
namespace Packing

variable {h i j k l n m a b c d t : ℕ} {z x y p : ℂ}
variable {L R W : List ℕ} {A X : Finset ℂ}

def evalAt {α : Type*} [Semiring α] (w : α) (L : List ℕ) := (L.map (w ^ ·)).sum

def digit (h : ℕ) (L : List ℕ) (i : ℕ) := (L.filter fun e => e%h == i).length

theorem digit_bound (hl : L.length ≤ 32) (i : ℕ) : digit h L i ≤ 32 :=
  (List.length_filter_le ..).trans hl

theorem digit_cons (h a i : ℕ) (L : List ℕ) :
    digit h (a::L) i = digit h L i + if a%h = i then 1 else 0 := by
  by_cases he : a%h = i <;> simp [digit,he]

theorem pack_cons (hh : 0 < h) (a : ℕ) (L : List ℕ) :
    pack h (digit h (a::L)) = 64^(a%h) + pack h (digit h L) := by
  simp_rw [pack,digit_cons,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib]
  rw [sum_ite_eq,ite_eq_left (mem_range.mpr (Nat.mod_lt a hh)),add_comm]

theorem reduce_pow (h a : ℕ) : 64^a ≡ 64^(a%h) [MOD 64^h - 1] := by
  have h₁ : 64^h ≡ 1 [MOD 64^h-1] := by
    have ht := Nat.modEq_zero_iff_dvd.mpr (dvd_refl (64^h - 1))
    have hp : 0 < (64:ℕ)^h := by positivity
    simpa [Nat.sub_add_cancel hp] using ht.add_right 1
  have he := (h₁.pow (a/h)).mul_left (64^(a%h))
  rwa [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,mul_one] at he

theorem read_nat (hh : 0 < h) (L : List ℕ) :
    evalAt (64:ℕ) L ≡ pack h (digit h L) [MOD 64^h-1] := by
  induction L with
  | nil => simp [pack,digit,evalAt,Nat.ModEq]
  | cons a L ih =>
    rw [pack_cons hh]
    exact (reduce_pow h a).add ih

theorem read_complex (hh : 0 < h) (hz : z^h = 1) (L : List ℕ) :
    evalAt z L = ∑ i ∈ range h, (digit h L i : ℂ)*z^i := by
  induction L with
  | nil => simp [digit,evalAt]
  | cons a L ih =>
    have he : z^a = z^(a%h) := by
      conv_lhs => rw [←Nat.mod_add_div a h,pow_add,pow_mul,hz,one_pow,mul_one]
    change z^a + evalAt z L = _
    rw [ih,he]
    simp_rw [digit_cons,Nat.cast_add,add_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,
      one_mul,zero_mul,sum_add_distrib]
    rw [sum_ite_eq,ite_eq_left (mem_range.mpr (Nat.mod_lt a hh)),add_comm]

end Packing
end Triple

end Trace

end Directions
