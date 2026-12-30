/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.Specialize

/-!
# Counting an intersection using base sixteen
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen.Packing

theorem or_sum (a b : ℕ) : (a ||| b) + (a &&& b) = a+b := by
  induction b using Nat.div2Induction generalizing a with
  | ind b ih =>
    obtain (rfl|h) := Nat.eq_zero_or_pos b
    · simp
    have h₁ := Nat.mod_add_div (a ||| b) 2
    have h₂ := Nat.mod_add_div (a &&& b) 2
    have h₃ := ih h (a := a/2)
    rw [Nat.or_mod_two, Nat.or_div_two] at h₁
    rw [show (a &&& b)%2 = (a%2 &&& b%2) from Nat.and_mod_two_pow (n := 1), Nat.and_div_two] at h₂
    have h₄ : (a%2 ||| b%2) + (a%2 &&& b%2) = a%2+b%2 := by
      rcases Nat.mod_two_eq_zero_or_one a with h|h <;>
        rcases Nat.mod_two_eq_zero_or_one b with k|k <;> rw [h,k] <;> decide
    omega

def encode (l : List ℕ) : ℕ :=
  l.foldr (fun x n => (1 <<< (4*x)) ||| n) 0

theorem encoded (l : List ℕ) (t : ℕ) :
    (encode l).testBit (4*t) = true ↔ t ∈ l := by
  induction l with
  | nil => simp [encode]
  | cons a l ih =>
    rw [show encode (a::l) = (1 <<< (4*a)) ||| encode l from rfl, Nat.testBit_or,
      Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,Bool.or_eq_true,ih,decide_eq_true_eq,
      List.mem_cons,mul_right_inj' (by decide : (4:ℕ) ≠ 0),eq_comm (a := a)]

theorem single (x t : ℕ) : ((1 <<< (4*t)) &&& x) =
    if x.testBit (4*t) then 1 <<< (4*t) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
  by_cases hk : 4*t=k
  · subst k
    split <;> simp_all
  split <;> simp_all

theorem encoded_count {l : List ℕ} (h : l.Nodup) (m : ℕ) :
    (encode l &&& m)%15 = l.countP (fun t => m.testBit (4*t)) % 15 := by
  induction l with
  | nil => simp [encode]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    rw [show encode (a::l) = (1 <<< (4*a)) ||| encode l from rfl,
      Nat.and_or_distrib_right,single, List.countP_cons]
    by_cases e : m.testBit (4*a) = true
    · have h₀ : ((1 <<< (4*a)) &&& (encode l &&& m)) = 0 := by
        rw [← Nat.and_assoc,single, ite_eq_right (mt (encoded l a).mp ha), Nat.zero_and]
      have h₁ := or_sum (1 <<< (4*a)) (encode l &&& m)
      rw [h₀, Nat.add_zero] at h₁
      have hp : (1 <<< (4*a)) % 15 = 1 := by
        rw [Nat.shiftLeft_eq,one_mul,pow_mul,Nat.pow_mod]
        norm_num
      rw [ite_eq_left e, ite_eq_left e,h₁,Nat.add_mod,hp,ih hl,Nat.add_comm 1,Nat.mod_add_mod]
    rw [ite_eq_right e,ite_eq_right e,Nat.zero_or,Nat.add_zero,ih hl]

end Fourteen.Packing
