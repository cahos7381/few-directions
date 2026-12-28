module

public import Directions.Occupancy.Basic

/-!
# Two tails of a probability measure on a line and the imbalance square
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Slab

open scoped Classical Pointwise
variable {m t x q a b d z : ℝ}


/-- A relaxed version of the two-sided mass selection inequality.
The lower endpoints, after centering, are a and -b. The variable p
is the amount selected on the positive side of the cut. -/
def TwoTails (a b m : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t < m → ∃ p : ℝ,
    a * p + b * (t - p) +
      (a + b) * (p * (m / 2 - t + p) + (t - p) * (m / 2 - p))
      ≤ 3 / 2 * t + (3 - a - b) * m ^ 2 / 16

theorem balance_square (hq : q = (a + b) / 2) (hd : d = 3 - a - b)
    (ht : 4 * q * t = 2 * q * m - d) (p : ℝ) :
    16 * q * (a * p + b * (t - p) +
      (a + b) * (p * (m / 2 - t + p) + (t - p) * (m / 2 - p)) -
      (3 / 2 * t + (3 - a - b) * m ^ 2 / 16)) =
    q * m * (4 * q * m - 4 * d - m * d) +
      (3 - 2 * a) * (3 - 2 * b) + (8 * q * (p - t / 2) + a - b) ^ 2 := by
  subst q d
  linear_combination - (4 * ((a + b) / 2) * t - (2 * ((a + b) / 2) * m -
    (3 - a - b))) * ht

theorem squeeze (ha : a ≤ 3 / 2) (hb : b ≤ 3 / 2) (hm : 0 < m)
    (ht : TwoTails a b m) (hq : q = (a + b) / 2) :
    4 * q * m ≤ (4 + m) * (3 - a - b) := by
  by_contra! hf
  let d := 3 - a - b
  have hd : 0 ≤ d := by unfold d; linarith
  have hm' : 0 < q * m := by
    change (4 + m) * d < _ at hf
    linarith [mul_nonneg hm.le hd]
  have hq' : 0 < q := pos_of_mul_pos_left hm' hm.le
  let u := (2 * q * m - d) / (4 * q)
  have hu : 4 * q * u = 2 * q * m - d :=
    mul_div_cancel₀ _ (by positivity)
  have upos : 0 < u := by
    apply div_pos _ (by positivity)
    change (4 + m) * d < _ at hf
    linarith [mul_nonneg hm.le hd]
  have ult : u < m := by
    apply (div_lt_iff₀ (by positivity : 0 < 4 * q)).2
    linarith
  obtain ⟨p, hp⟩ := ht u upos ult
  have hleft := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 16 * q)
    (sub_nonpos.mpr hp)
  rw [balance_square hq (show d = _ from rfl) hu] at hleft
  have hpos : 0 < 4 * q * m - 4 * d - m * d := by
    change (4 + m) * d < _ at hf
    linarith
  linarith [mul_pos hm' hpos, mul_nonneg (by linarith : 0 ≤ 3 - 2 * a)
    (by linarith : 0 ≤ 3 - 2 * b), sq_nonneg (8 * q * (p - u / 2) + a - b)]

theorem tail_linear (ha : a ≤ 3 / 2) (hb : b ≤ 3 / 2) (hm : 0 < m)
    (ht : TwoTails a b m) :
    (4 + 3 * m) * ((a + b) / 2) ≤ 6 + 3 / 2 * m := by
  linarith [squeeze ha hb hm ht rfl]

theorem tail_bound (ha : a ≤ 3 / 2) (hb : b ≤ 3 / 2) (hm : 0 < m)
    (ht : TwoTails a b m) :
    (a + b) / 2 ≤ 1 / 2 + 1 / (1 + 3 / 4 * m) := by
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith [tail_linear ha hb hm ht]

/-- A rational upper approximation which suffices for the integral estimate. -/
def cap (u : ℝ) : ℝ := 3 / 2 - 3 / 4 * (1 - u) + 9 / 16 * (1 - u) ^ 2

theorem cap_bound (ha : a ≤ 3 / 2) (hb : b ≤ 3 / 2) (hm : 0 < m)
    (ht : TwoTails a b m) :
    (a + b) / 2 ≤ cap (1 - m) := by
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4 + 3 * m)).mp
  unfold cap
  linarith [tail_linear ha hb hm ht, pow_nonneg hm.le 3]

end Slab

end Directions
