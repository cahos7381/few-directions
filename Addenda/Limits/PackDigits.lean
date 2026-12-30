module

public import Addenda.Configurations.SevenTable

/-!
# Uniqueness of a short cyclic base-64 expansion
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

def pack (h : ℕ) (f : ℕ → ℕ) := ∑ j ∈ range h, f j * 64^j

theorem pack_succ (f : ℕ → ℕ) (h : ℕ) :
    pack (h+1) f = f 0 + 64 * pack h (fun j => f (j+1)) := by
  rw [pack,sum_range_succ',pack,mul_sum,add_comm]
  simp_rw [pow_succ]
  simp only [pow_zero,mul_one]
  congr 1
  exact sum_congr rfl (fun _ _ => by ring)

theorem small (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 32) (hh : 0 < h) : pack h f < 64^h-1 := by
  suffices H : ∀ k, pack k f * 63 + 32 ≤ 32*64^k by
    have hl : 64^1 ≤ (64:ℕ)^h := Nat.pow_le_pow_right (by decide) hh
    have := H h
    omega
  intro k
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    have ht := Nat.mul_le_mul_right (64^k) (hf k)
    rw [pack,sum_range_succ,pow_succ]
    unfold pack at ih
    omega

theorem injective {f g : ℕ → ℕ} (hf : ∀ i, f i ≤ 32) (hg : ∀ i, g i ≤ 32)
    (he : pack h f = pack h g) : ∀ i < h, f i = g i := by
  induction h generalizing f g with
  | zero => simp
  | succ h ih =>
    rw [pack_succ,pack_succ] at he
    have hf' := hf 0
    have hg' := hg 0
    have h₀ := congrArg (· % 64) he
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show f 0 < 64 by omega),
      Nat.mod_eq_of_lt (show g 0 < 64 by omega)] at h₀
    rw [h₀] at he
    have h₁ := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 64) (Nat.add_left_cancel he)
    rintro (_|i) hi
    · exact h₀
    exact ih (fun j => hf (j+1)) (fun j => hg (j+1)) h₁ i (by omega)

end Packing
end Triple

end Trace

end Directions
