/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Dimension.DimWords

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace Dimension
open Fibres Real
variable {A : Finset ℂ} {e : ℕ} {ι : Type*} {v : ι → ℂ}

variable {x y z W : ℝ}

/-- A convexity step inverting the logarithm without losing an iterated logarithm. -/
theorem tangent (d : ℕ) (hx : 0 < x) (hz : 0 < z) (hW : 0 < W) :
    x^d * (1 + log W) ≤ (z^d)*W + d * (x^d * log (x/z)) := by
  have hy := log_le_sub_one_of_pos (show 0 < W/(x/z)^d by positivity)
  rw [log_div hW.ne' (by positivity), log_pow] at hy
  have hw : x^d * (W / (x/z)^d) = z^d * W := by
    rw [div_pow]
    field_simp
  have hu := mul_le_mul_of_nonneg_left hy (pow_nonneg hx.le d)
  linarith only [hw,hu]

/-- The reciprocal of the dimension-dependent constant in the geometric lower bound. -/
def cost (d : ℕ) : ℝ := (4*exp 1)^d + d * (2 * (2*(d:ℝ))^d)

theorem cost_pos (d : ℕ) : 0 < cost d := by unfold cost; positivity

private theorem slope (hd : 1 ≤ d) (hk : 2 ≤ k) (he : 0 < e)
    (h : ∀ n : ℕ, 4*e ≤ k → 2*(d*n*e) ≤ k →
      ((n:ℝ)+1)^d * (log ((k:ℝ)/(4*e))-1) ≤ 2 * log k) :
    ((k:ℝ)/e)^d * log (((k:ℝ)/e)/(4*exp 1)) ≤
      2 * (2*(d:ℝ))^d * log k := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1≤k by omega)
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have he' : 0 < (e:ℝ) := Nat.cast_pos.mpr he
  have lk := log_nonneg hk'
  rw [show ((k:ℝ)/e)/(4*exp 1) = ((k:ℝ)/(4*e))/exp 1 by ring,
    log_div (by positivity) (by positivity), log_exp]
  by_cases hl : 0 < log ((k:ℝ)/(4*e))-1
  · have hm : 4*e ≤ k := by
      by_contra! hn
      have hx : (k:ℝ)/(4*e) ≤ 1 := (div_le_one (by positivity)).mpr
        (by exact_mod_cast hn.le)
      have := log_nonpos (by positivity) hx
      linarith only [this,hl]
    let n := ⌊((k:ℝ)/e)/(2*d)⌋₊
    have hn : (n:ℝ) ≤ ((k:ℝ)/e)/(2*d) := Nat.floor_le (by positivity)
    have hc : 2*(d*n*e) ≤ k := by
      have hy := (le_div_iff₀ he').mp ((le_div_iff₀ (by positivity)).mp hn)
      exact_mod_cast (show 2*((d:ℝ)*n*e) ≤ k by linarith only [hy])
    have hu : (k:ℝ)/e ≤ 2*d*((n:ℝ)+1) := by
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _).le
    calc
      _ ≤ (2*d*((n:ℝ)+1))^d * (log ((k:ℝ)/(4*e))-1) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu _) hl.le
      _ = (2*(d:ℝ))^d * (((n:ℝ)+1)^d * (log ((k:ℝ)/(4*e))-1)) := by
        rw [mul_pow, mul_assoc]
      _ ≤ (2*(d:ℝ))^d * (2*log k) :=
        mul_le_mul_of_nonneg_left (h n hm hc) (by positivity)
      _ = _ := by ring
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hl)).trans
      (by positivity)

/-- Invert the finite box inequality, including bounded point sets. -/
theorem inverse (hd : 1 ≤ d) (hk : 2 ≤ k) (he : 0 < e)
    (h : ∀ n : ℕ, 4*e ≤ k → 2*(d*n*e) ≤ k →
      ((n:ℝ)+1)^d * (log ((k:ℝ)/(4*e))-1) ≤ 2 * log k) :
    (cost d)⁻¹ * (k:ℝ)^d * (1 + log (1 + log (1+k:ℝ))) ≤
      (e:ℝ)^d * (1 + log (1+k:ℝ)) := by
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  let W := 1 + log (1+k:ℝ)
  have hw : 0 < W := by unfold W; linarith [log_nonneg (show 1 ≤ 1+(k:ℝ) by linarith)]
  have hl : log k ≤ W := (log_le_log hk' (show (k:ℝ)≤1+k by linarith)).trans
    (show log (1+k:ℝ) ≤ W by unfold W; linarith)
  have ht : ((k:ℝ)/e)^d * (1+log W) ≤ cost d * W := by
    refine (tangent d (by positivity) (show 0 < 4*exp 1 by positivity) hw).trans ?_
    unfold cost
    rw [add_mul, mul_assoc (d:ℝ)]
    refine add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (slope hd hk he h).trans (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [div_pow, div_mul_eq_mul_div] at ht
  rw [mul_assoc, inv_mul_le_iff₀ (cost_pos d)]
  refine ((div_le_iff₀ (by positivity)).mp ht).trans_eq ?_
  dsimp [W]
  ring

end Dimension

end ComplexGap


end Directions.Critical
