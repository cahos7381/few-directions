import Directions.Rotation.Volterra27Polynomial

/-!
# An upper bound for the single-tail test

The ratio (b - 1/2 + 2t)/(t + H) has positive denominator, 0 ≤ b ≤ 1,
2t² ≤ (1-b)² and a uniform upper bound H on b x - P(x) over [0, 1].
The bound here only limits this method of estimating the constant.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
noncomputable section

namespace Directions.RotationEnvelope29

open Finset

/-- j = i+2. The coefficient is 1/(2j(j-1)(1-2^(1-j))). -/
def coeff (i : ℕ) : ℝ :=
  (2:ℝ)^i / (((i:ℝ)+2)*((i:ℝ)+1)*(2^(i+1)-1))

/-- n terms, through degree n+1. -/
def part (n : ℕ) (x : ℝ) := ∑ i ∈ range n, coeff i * x^(i+2)

theorem old_polynomial (x : ℝ) : part 5 x = Volterra.poly x := by
  norm_num [part, coeff, sum_range_succ, Volterra.poly]
  ring

/- One evaluation of the polynomial suffices. The two strict
   inequalities certify the endpoints of an affine function of b. -/
theorem certificate {b t H R v x y : ℝ}
    (hb : b ∈ Set.Icc (0:ℝ) 1) (ht : 2*t^2 ≤ (1-b)^2)
    (hd : 0 < t+H) (hv : 0 ≤ v) (hv' : 1 ≤ 2*v^2)
    (hr : 0 < R) (hr' : R ≤ 2)
    (hx : b*x-y ≤ H)
    (h₀ : (2-R)*v + R*y < 1/2)
    (h₁ : 1/2 + R*y < R*x) :
    (b-1/2+2*t)/(t+H) < R := by
  have h : t ≤ v*(1-b) := by
    have ha : 0 ≤ v*(1-b) := mul_nonneg hv (sub_nonneg.mpr hb.2)
    by_contra! he
    have hp := mul_pos (sub_pos.mpr he) (show 0 < t + v*(1-b) by linarith)
    linarith only [hp,ht,mul_le_mul_of_nonneg_right hv' (sq_nonneg (1-b))]
  have hlin : (1-b)*((2-R)*v + R*y-1/2) + b*(1/2+R*y-R*x) < 0 := by
    rcases hb.1.eq_or_lt with he|he
    · rw [← he]
      linarith only [h₀]
    exact add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb.2) (sub_nonpos.mpr h₀.le))
      (mul_neg_of_pos_of_neg he (sub_neg.mpr h₁))
  apply (div_lt_iff₀ hd).mpr
  linarith only [hlin,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hr'),
    mul_le_mul_of_nonneg_left hx hr.le]

/-- Even the best adjustment of the parameters in the degree-six method
stays below 1.520449014841. -/
theorem six {b t H : ℝ}
    (hb : b ∈ Set.Icc (0:ℝ) 1) (ht : 2*t^2 ≤ (1-b)^2)
    (hd : 0 < t+H) (hc : ∀ x ∈ Set.Icc (0:ℝ) 1, b*x - Volterra.poly x ≤ H) :
    (b-1/2+2*t)/(t+H) < 1520449014841/1000000000000 := by
  refine certificate (v:=70710678118655/100000000000000) hb ht hd
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hc (43467833516173/100000000000000) (by constructor <;> norm_num)) ?_ ?_
  all_goals norm_num [Volterra.poly]

def X : ℝ := 4347096910681466/10000000000000000
def Y : ℝ := 10589731641074166/100000000000000000
def V : ℝ := 70710678118654753/100000000000000000
def R : ℝ := 152062403527531/100000000000000

theorem coeff_bounds (i : ℕ) : 0 ≤ coeff i ∧ coeff i ≤
    1 / (((i:ℝ)+2)*((i:ℝ)+1)) := by
  have hh : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  have hd : (2:ℝ)^i ≤ 2^(i+1)-1 := by rw [pow_succ]; linarith
  have he : (0:ℝ) < 2^(i+1)-1 := by linarith
  unfold coeff
  constructor
  · exact div_nonneg (by positivity) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ ((i:ℝ)+2)*(i+1) by positivity)]

theorem tail_coeff {i : ℕ} (hi : 33 ≤ i) : coeff i ≤ 1/1190 := by
  have hh : (33:ℝ) ≤ i := by exact_mod_cast hi
  refine (coeff_bounds i).2.trans (one_div_le_one_div_of_le (by norm_num) ?_)
  nlinarith

def rest (n : ℕ) := X^(n+2)/(1190*(1-X))

theorem base : part 33 X + rest 33 ≤ Y := by
  norm_num [part, sum_range_succ, coeff, rest, X, Y]

theorem upper (n : ℕ) : part n X ≤ Y := by
  have hx : 0 < X := by norm_num [X]
  have hx' : 0 < 1-X := by norm_num [X]
  have hr (k : ℕ) : 0 ≤ rest k := by unfold rest; positivity
  rcases le_total n 33 with hn|hn
  · have hh : part n X ≤ part 33 X := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono hn)
      exact fun i _ _ => mul_nonneg (coeff_bounds i).1 (by positivity)
    linarith only [hh,base,hr 33]
  have hh : part n X + rest n ≤ Y := by
    induction n, hn using Nat.le_induction with
    | base => exact base
    | succ i hi ih =>
      have he : rest i = 1/1190 * X^(i+2) + rest (i+1) := by
        unfold rest
        rw [show i+1+2 = (i+2)+1 by omega, pow_succ]
        field_simp
        ring
      rw [he,part] at ih
      rw [part, sum_range_succ]
      linarith only [ih,mul_le_mul_of_nonneg_right (tail_coeff hi) (show 0 ≤ X^(i+2) by positivity)]
  linarith only [hh,hr n]

/-- Applies also to any other minorant bounded by Y at the single test point X. -/
theorem cap {b t H : ℝ}
    (hb : b ∈ Set.Icc (0:ℝ) 1) (ht : 2*t^2 ≤ (1-b)^2)
    (hd : 0 < t+H) (hc : b*X-Y ≤ H) :
    (b-1/2+2*t)/(t+H) < R := by
  refine certificate (v:=V) hb ht hd ?_ ?_ ?_ ?_ hc ?_ ?_
  all_goals norm_num [X, Y, V, R]

theorem all_degrees (n : ℕ) {b t H : ℝ}
    (hb : b ∈ Set.Icc (0:ℝ) 1) (ht : 2*t^2 ≤ (1-b)^2)
    (hd : 0 < t+H) (hc : ∀ x ∈ Set.Icc (0:ℝ) 1, b*x - part n x ≤ H) :
    (b-1/2+2*t)/(t+H) < R := by
  apply cap hb ht hd
  exact (sub_le_sub_left (upper n) _).trans (hc X (by constructor <;> norm_num [X]))

theorem limit_series {b t H : ℝ}
    (hb : b ∈ Set.Icc (0:ℝ) 1) (ht : 2*t^2 ≤ (1-b)^2)
    (hd : 0 < t+H)
    (hc : ∀ x ∈ Set.Icc (0:ℝ) 1, b*x - (∑' i : ℕ, coeff i * x^(i+2)) ≤ H) :
    (b-1/2+2*t)/(t+H) < R := by
  apply cap hb ht hd
  have h : (∑' i : ℕ, coeff i * X^(i+2)) ≤ Y := by
    by_cases hs : Summable (fun i : ℕ => coeff i * X^(i+2))
    · exact le_of_tendsto hs.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall upper)
    rw [tsum_eq_zero_of_not_summable hs]
    norm_num [Y]
  exact (sub_le_sub_left h _).trans (hc X (by constructor <;> norm_num [X]))

theorem gap : 0 < R - 17464090661565/11484818243323 ∧
    R - 17464090661565/11484818243323 < 28/10^15 := by
  norm_num [R]

end Directions.RotationEnvelope29

#print axioms Directions.RotationEnvelope29.six
#print axioms Directions.RotationEnvelope29.all_degrees
#print axioms Directions.RotationEnvelope29.limit_series
#print axioms Directions.RotationEnvelope29.gap
