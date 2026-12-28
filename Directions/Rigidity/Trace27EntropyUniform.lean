module

public import Directions.Rigidity.Trace27EntropyDivergence

/-!
# Uniform bounds for the regularized field and its mixed coefficient
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Wolff

open Filter Complex
open scoped Topology Classical

variable {u f g : ℂ → ℝ} {z v w : ℂ} {a b c d h r t R M C x y : ℝ}

open Real

variable {ε p q : ℝ}

def sizeCap (M : ℝ) := 2*M^2+1
def fieldCap (M : ℝ) := sizeCap M + (M+1)*(π/2)

theorem atan_bound (x : ℝ) : |Real.arctan x| ≤ π/2 :=
  abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le,(Real.arctan_lt_pi_div_two x).le⟩

theorem side_ge (ε x : ℝ) : |x| ≤ side ε x := by
  simpa only [side,Real.sqrt_sq_eq_abs] using
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε) : x^2 ≤ x^2 + ε^2)

theorem cross_bound (hε : 0 < ε) (x y : ℝ) : |cross ε x y| ≤ π/2 := by
  rw [cross,abs_mul,abs_div,abs_of_pos (side_pos hε y)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (side_pos hε y)).mpr
    (side_ge _ _))).trans (atan_bound _)

theorem log_times_bound (hx : |x| ≤ t) (ht : 0 < t) (hC : 1 ≤ C) (htc : t^2 ≤ C) :
    |x*Real.log t| ≤ C := by
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans
  rcases le_total 1 t with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    exact (mul_le_mul_of_nonneg_left (Real.log_le_self ht.le) ht.le).trans
      ((sq t).ge.trans htc)
  rw [abs_of_nonpos (Real.log_nonpos ht.le h),← Real.log_inv]
  exact (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) ht.le).trans
    ((mul_inv_cancel₀ ht.ne').le.trans hC)

theorem power_bound (hε : 0 < ε) (he : ε ≤ 1) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    x^2+y^2+ε^2 ≤ sizeCap M := by
  have hx' : x^2 ≤ M^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hy' : y^2 ≤ M^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hy 2
  unfold sizeCap
  linarith only [hx',hy',pow_le_pow_left₀ hε.le he 2]

theorem logSize_bound (hε : 0 < ε) (he : ε ≤ 1) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    logSize ε x y ≤ sizeCap M := by
  have hp : 0 < x^2+y^2+ε^2 := by positivity
  unfold logSize
  linarith only [hp,Real.log_le_self hp.le,power_bound hε he hx hy]

theorem field_bound (hε : 0 < ε) (he : ε ≤ 1) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |field ε x y| ≤ fieldCap M := by
  have hp : 0 < x^2+y^2+ε^2 := by positivity
  have hm : 0 ≤ M := (abs_nonneg _).trans hx
  have ht : |x| ≤ Real.sqrt (x^2+y^2+ε^2) := by
    rw [← Real.sqrt_sq_eq_abs x]
    exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg y,sq_nonneg ε])
  rw [field_formula,fieldCap]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [logSize,← Real.log_sqrt hp.le]
    exact log_times_bound ht (Real.sqrt_pos_of_pos hp)
      (by unfold sizeCap; linarith only [sq_nonneg M])
      (by rw [Real.sq_sqrt hp.le]; exact power_bound hε he hx hy)
  have hs : side ε y ≤ M+1 := by
    apply (Real.sqrt_le_iff).mpr
    have hy' : y^2 ≤ M^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hy 2
    exact ⟨by positivity, by linarith only [hy',hm,pow_le_pow_left₀ hε.le he 2]⟩
  rw [abs_mul,abs_of_pos (side_pos hε y)]
  exact mul_le_mul hs (atan_bound _) (abs_nonneg _) (by positivity)

theorem field_bound_x (hε : 0 < ε) (he : ε ≤ 1)
    (hx : ∀ z ∈ Q R, |dx u z| ≤ M) (hy : ∀ z ∈ Q R, |dy u z| ≤ M) :
    ∀ z ∈ Q R, |fieldX ε u z| ≤ fieldCap M :=
  fun z hz => field_bound hε he (hx z hz) (hy z hz)

theorem field_bound_y (hε : 0 < ε) (he : ε ≤ 1)
    (hx : ∀ z ∈ Q R, |dx u z| ≤ M) (hy : ∀ z ∈ Q R, |dy u z| ≤ M) :
    ∀ z ∈ Q R, |fieldY ε u z| ≤ fieldCap M :=
  fun z hz => field_bound hε he (hy z hz) (hx z hz)

end Wolff
end Directions
