module

public import Directions.Rigidity.Trace27EntropyUniform

/-!
# Pointwise limit of the off-diagonal coefficient in the divergence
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

theorem arctan_sign (x : ℝ) (hy : y ≠ 0) :
    y / |y| * Real.arctan (x / |y|) = Real.arctan (x/y) := by
  rcases hy.lt_or_gt with h | h
  · rw [abs_of_neg h,div_neg,div_self hy,div_neg,Real.arctan_neg,neg_mul,one_mul,neg_neg]
  rw [abs_of_pos h,div_self hy,one_mul]

theorem cross_tends (x : ℝ) (hy : y ≠ 0) :
    Tendsto (fun ε => cross ε x y) (𝓝[>] (0:ℝ)) (𝓝 (Real.arctan (x/y))) := by
  have ht : Tendsto (fun ε : ℝ => side ε y) (𝓝[>] 0) (𝓝 |y|) := by
    have hc : Continuous (fun ε : ℝ => side ε y) := by unfold side; fun_prop
    simpa [side,Real.sqrt_sq_eq_abs] using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0:ℝ)) (hc.continuousAt (x := 0)))
  have hu := ht
  have ha : |y| ≠ 0 := abs_ne_zero.mpr hy
  rw [← arctan_sign x hy]
  exact (tendsto_const_nhds.div ht ha).mul
    ((Real.continuous_arctan.tendsto (x/|y|)).comp (tendsto_const_nhds.div hu ha))

theorem angle_pair (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.arctan (x/y) + Real.arctan (y/x) = π/2 * polarity x y := by
  rw [show y/x = (x/y)⁻¹ by rw [inv_div]]
  rcases lt_or_gt_of_ne (div_ne_zero hx hy) with h | h
  · have ht : x*y < 0 := by
      rcases div_neg_iff.mp h with h|h
      · exact mul_neg_of_pos_of_neg h.1 h.2
      exact mul_neg_of_neg_of_pos h.1 h.2
    rw [Real.arctan_inv_of_neg h,polarity,ite_eq_right ht.not_gt,ite_eq_left ht]
    ring
  have ht : 0 < x*y := by
    rcases div_pos_iff.mp h with h|h
    · exact mul_pos h.1 h.2
    exact mul_pos_of_neg_of_neg h.1 h.2
  rw [Real.arctan_inv_of_pos h,polarity,ite_eq_left ht]
  ring

theorem angle_limit (x y : ℝ) :
    Tendsto (fun ε => cross ε x y + cross ε y x) (𝓝[>] (0:ℝ)) (𝓝 (π/2*polarity x y)) := by
  by_cases hx : x = 0
  · simp [hx,cross,polarity]
  by_cases hy : y = 0
  · simp [hy,cross,polarity]
  rw [← angle_pair hx hy]
  exact (cross_tends _ hy).add (cross_tends _ hx)

end Wolff
end Directions
