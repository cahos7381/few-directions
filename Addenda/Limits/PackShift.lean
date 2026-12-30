module

public import Addenda.Limits.PackFourier

/-!
# Three cyclic differences supported on the primitive characters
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

def pos (a b c : ℕ) (W : List ℕ) :=
  W.map (a+·) ++ W.map (b+·) ++ W.map (c+·) ++ W.map (a+b+c+·)

def neg (a b c : ℕ) (W : List ℕ) :=
  W ++ W.map (a+b+·) ++ W.map (a+c+·) ++ W.map (b+c+·)

def gap {α : Type*} [CommRing α] (w : α) (a b c : ℕ) :=
  (w^a-1)*(w^b-1)*(w^c-1)

def weight (a b c : ℕ) : ℕ := (64^a-1)*(64^b-1)*(64^c-1)

theorem plus {α : Type*} [CommSemiring α] (w : α) (a : ℕ) (W : List ℕ) :
    evalAt w (W.map (a+·)) = w^a*evalAt w W := by
  induction W with
  | nil => simp [evalAt]
  | cons i W ih =>
    change w^(a+i) + evalAt w (W.map (a+·)) = w^a*(w^i+evalAt w W)
    rw [ih,pow_add,mul_add]

theorem append {α : Type*} [Semiring α] (w : α) (L R : List ℕ) :
    evalAt w (L ++ R) = evalAt w L + evalAt w R := by
  simp [evalAt]

theorem shift {α : Type*} [CommRing α] (w : α) (a b c : ℕ) (W : List ℕ) :
    evalAt w (pos a b c W) - evalAt w (neg a b c W) = evalAt w W * gap w a b c := by
  simp only [pos,neg,append,plus,gap,pow_add]
  ring

theorem cast_eval (W : List ℕ) :
    ((evalAt 64 W : ℕ) : ℤ) = evalAt 64 W := by
  induction W with
  | nil => simp [evalAt]
  | cons i W ih =>
    change ((↑((64:ℕ)^i+evalAt 64 W)):ℤ) = 64^i + evalAt 64 W
    rw [Nat.cast_add,ih,Nat.cast_pow,Nat.cast_ofNat]

theorem cast_weight (a b c : ℕ) : (weight a b c : ℤ) = gap 64 a b c := by
  have ht (u : ℕ) : 1 ≤ (64:ℕ)^u := Nat.one_le_pow _ _ (by decide)
  simp only [weight,Nat.cast_mul,Nat.cast_sub (ht _),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,gap]

theorem shift_nat (W : List ℕ) (a b c : ℕ) :
    evalAt (64:ℕ) W * weight a b c + evalAt 64 (neg a b c W) = evalAt 64 (pos a b c W) := by
  have he := (sub_eq_iff_eq_add.mp (shift (64:ℤ) a b c W)).symm
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_add,Nat.cast_mul,cast_weight,cast_eval,cast_eval,cast_eval,he]

end Packing
end Triple

end Trace

end Directions
