/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderParallel

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

namespace Cubic

open ShortAsym System.TripodOrder

/-! Arithmetic modulo h³−h²−1 for the cubic tripod. -/

structure Z where
  a : ℤ
  b : ℤ
  c : ℤ

namespace Z

def eval (x : Z) : ℝ := x.a + x.b*h + x.c*h^2

def sub (x y : Z) : Z := ⟨x.a-y.a,x.b-y.b,x.c-y.c⟩

def mul (x y : Z) : Z :=
  let d := x.b*y.c + x.c*y.b
  let e := x.c*y.c
  ⟨x.a*y.a+d+e,x.a*y.b+x.b*y.a+e,x.a*y.c+x.b*y.b+x.c*y.a+d+e⟩

def neg (x : Z) : Z := ⟨-x.a,-x.b,-x.c⟩

theorem cube : h^3 = h^2+1 := by
  rw [pow_succ,sq,mul_comm]
  exact cubic.2.2.law

theorem sub_eval (x y : Z) : (x.sub y).eval = x.eval-y.eval := by
  simp only [eval,sub,Int.cast_sub]
  ring

theorem neg_eval (x : Z) : x.neg.eval = -x.eval := by
  simp only [eval,neg,Int.cast_neg]
  ring

theorem mul_eval (x y : Z) : (x.mul y).eval = x.eval*y.eval := by
  have hf : h^4 = h^2+h+1 := by linear_combination (h+1)*cube
  simp only [eval,mul,Int.cast_add,Int.cast_mul]
  linear_combination -(x.b*y.c+x.c*y.b : ℝ)*cube - (x.c*y.c : ℝ)*hf

def lower (x : Z) : ℤ :=
  100*x.a + (if 0 ≤ x.b then 140*x.b else 150*x.b) +
    (if 0 ≤ x.c then 196*x.c else 225*x.c)

theorem lower_le (x : Z) : (x.lower : ℝ) ≤ 100*x.eval := by
  have hl := cubic.1
  have hu := cubic.2.1
  have hx : 196 ≤ 100*h^2 := by nlinarith
  have hy : 100*h^2 ≤ 225 := by nlinarith
  have hb : ((if 0 ≤ x.b then 140*x.b else 150*x.b : ℤ) : ℝ) ≤ 100*(x.b*h) := by
    split
    · next h₁ =>
        push_cast
        have ht : 0 ≤ (x.b:ℝ) := by exact_mod_cast h₁
        nlinarith
    next h₁ =>
      push_cast
      have ht : (x.b:ℝ) ≤ 0 := by exact_mod_cast (not_le.mp h₁).le
      nlinarith
  have hc : ((if 0 ≤ x.c then 196*x.c else 225*x.c : ℤ) : ℝ) ≤ 100*(x.c*h^2) := by
    split
    · next h₁ =>
        push_cast
        have ht : 0 ≤ (x.c:ℝ) := by exact_mod_cast h₁
        nlinarith
    next h₁ =>
      push_cast
      have ht : (x.c:ℝ) ≤ 0 := by exact_mod_cast (not_le.mp h₁).le
      nlinarith
  unfold lower eval
  push_cast at hb hc ⊢
  linarith only [hb,hc]

def zero (x : Z) : Bool := x.a == 0 && x.b == 0 && x.c == 0
def safe (x : Z) : Bool := x.zero || 0 < x.lower || 0 < x.neg.lower

theorem zero_iff {x : Z} (h : x.safe = true) : x.zero = true ↔ x.eval = 0 := by
  constructor
  · simp only [zero,Bool.and_eq_true,beq_iff_eq]
    rintro ⟨⟨e,f⟩,g⟩
    simp [eval,e,f,g]
  intro he
  simp only [safe,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (h|h)|h
  · exact h
  · have ht : (0:ℝ) < x.lower := by exact_mod_cast h
    linarith [x.lower_le]
  have ht : (0:ℝ) < x.neg.lower := by exact_mod_cast h
  linarith [x.neg.lower_le,x.neg_eval]

end Z
end Cubic

end OrderTypes

end Directions.Critical
