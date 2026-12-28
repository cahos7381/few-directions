module

public import Directions.Reduction.Trace27Median

/-!
# Polynomial certificates for the weighted median comparison
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Volterra

open Slab Trace

/-- The barrier for the difference of two moment functions. -/
def barrier (a : ℝ) := a^2/4 + a^3/12 + a^4/24 + a^5/40 + a^6/60

/-- Its derivative, used only through a one-sided secant bound. -/
def slopeBound (a : ℝ) := a/2 + a^2/4 + a^3/6 + a^4/8 + a^5/10

/-- Recover the moment barrier from its difference under halving. -/
def poly (a : ℝ) := a^2/2 + a^3/9 + a^4/21 + 2*a^5/75 + 8*a^6/465

theorem barrier_zero : barrier 0 = 0 := by norm_num [barrier]

theorem barrier_identity (a : ℝ) : poly a = barrier a + 2 * poly (a/2) := by
  unfold poly barrier
  ring

theorem barrier_slope {a : ℝ} (ha : 0 ≤ a) :
    (1-a) * slopeBound a + barrier a ≤ a / 2 := by
  unfold barrier slopeBound
  linarith only [pow_nonneg ha 6]

theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    x^(n+1) + (n+1:ℝ) * x^n * (y-x) ≤ y^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left ih hy
    simp only [Nat.cast_succ, pow_succ] at h ⊢
    have h' : 0 ≤ (n+1:ℝ) * x^n * (y-x)^2 := by positivity
    linarith only [h, h']

theorem barrier_secant {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    barrier a - barrier b ≤ (a-b) * slopeBound a := by
  unfold barrier slopeBound
  have h1 := tangent ha hb 1
  have h2 := tangent ha hb 2
  have h3 := tangent ha hb 3
  have h4 := tangent ha hb 4
  have h5 := tangent ha hb 5
  norm_num at h1 h2 h3 h4 h5
  linarith only [h1, h2, h3, h4, h5]

theorem poly_le_square {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) : poly a ≤ a^2 := by
  unfold poly
  have h (n : ℕ) (hn : 2 ≤ n) := pow_le_pow_of_le_one ha hb hn
  linarith only [h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide),
    sq_nonneg a]

/-- The left-hand side is the largest permissible weighted upper-tail integral
after subtracting the degree-six moment barrier. -/
theorem poly_cap {a : ℝ} (ha : 0 ≤ a) :
    (13/25:ℝ) * a - poly a ≤ 12021/100000 := by
  have ht (n : ℕ) := tangent (show 0 ≤ (7/16:ℝ) by norm_num) ha n
  have h2 := ht 2
  have h3 := ht 3
  have h4 := ht 4
  have h5 := ht 5
  norm_num at h2 h3 h4 h5
  unfold poly
  linarith only [h2, h3, h4, h5, sq_nonneg (a - (7/16 - 192597/50790400))]


end Directions.Volterra
