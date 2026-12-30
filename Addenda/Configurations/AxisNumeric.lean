module

public import Addenda.Configurations.AxisDefect

/-!
# Explicit finite errors for the two asymptotic regimes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

namespace Numeric

variable {j f e i g : ℕ}

theorem choose (k : ℕ) : 2*k.choose 2 + k = k^2 := by
  have he := Nat.descFactorial_eq_factorial_mul_choose k 2
  rw [Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.descFactorial_zero,
    show Nat.factorial 2 = 2 by decide] at he
  rw [←he,Nat.sub_zero,mul_one]
  rcases k with _|k
  · decide
  rw [Nat.succ_sub_one];ring

theorem cap (hs : 2*k ≤ n) : 8*k.choose 2 ≤ n^2 := by
  have := choose k
  nlinarith [Nat.pow_le_pow_left hs 2]

theorem one (h₁ : 2*k ≤ n) (h₂ : n ≤ 2*k+9) (he : e ≤ 10^26*n)
    (hc : f = k.choose 2 + e) :
    n^2 ≤ 8*f + 20*n ∧ 8*f ≤ n^2 + 8*10^26*n := by
  have := cap h₁
  have hx := choose k
  constructor
  · nlinarith [Nat.mul_le_mul h₂ h₂,Nat.mul_le_mul_right (2*k+9) h₂,
      Nat.mul_le_mul_left n h₂,Nat.mul_le_mul_right (2*k) h₂]
  omega

theorem two (h₁ : 2*k ≤ n) (h₂ : 2*m ≤ n) (h₃ : n ≤ k+m+11)
    (hj : 4*j ≤ n) (he : e ≤ 352800*n) (hc : f+j = k.choose 2 + m.choose 2 + e) :
    n^2 ≤ 4*f + 25*n ∧ 4*f ≤ n^2 + 1411200*n := by
  have hb := cap h₁
  have ht := cap h₂
  constructor
  · have hh : n^2 ≤ (k+m)^2 + 22*n := by
      have := Nat.pow_le_pow_left (show n-11 ≤ k+m by omega) 2
      by_cases hn : 11 ≤ n
      · have hx : n = (n-11)+11 := by omega
        nlinarith [congrArg (fun x : ℕ => x^2) hx]
      nlinarith
    have hs : (k+m)^2 ≤ 2*k^2 + 2*m^2 := by
      nlinarith [sq_nonneg ((k:ℤ)-m)]
    have := choose k
    have := choose m
    omega
  omega

end Numeric

end Trace

end Directions
