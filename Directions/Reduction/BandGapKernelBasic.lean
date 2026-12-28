module

public import Directions.Occupancy.Chart
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A three-Lipschitz angular kernel and its exact secants
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

/-- The odd cubic angular kernel, extended by zero at the origin. -/
def spin (z : ℂ) : ℂ := z * code z

theorem code_cancel (z : ℂ) : code z * conj z = z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [code, div_mul_cancel₀ _ (by simpa using hz)]

theorem code_bound (z : ℂ) : ‖code z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz, code]
  exact le_of_eq (code_norm hz)

theorem code_measurable : Measurable code :=
  measurable_id.div continuous_conj.measurable

theorem code_cont {z : ℂ} (hz : z ≠ 0) : ContinuousAt code z :=
  continuousAt_id.div continuous_conj.continuousAt (by simpa using hz)

theorem spin_norm (z : ℂ) : ‖spin z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [spin, hz]
  rw [spin, norm_mul, code_norm hz, mul_one]

theorem spin_odd (z : ℂ) : spin (-z) = -spin z := by simp [spin]

theorem spin_sub (z w : ℂ) :
    spin z - spin w =
      (z - w) * (code z + code w) - conj (z - w) * (code z * code w) := by
  rw [spin, spin, map_sub]
  linear_combination code w * code_cancel z - code z * code_cancel w

theorem spin_lip (z w : ℂ) : ‖spin z - spin w‖ ≤ 3 * ‖z - w‖ := by
  rw [spin_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_conj, norm_mul]
  have h₁ := (norm_add_le (code z) (code w)).trans (add_le_add (code_bound z) (code_bound w))
  have h₂ := mul_le_mul (code_bound z) (code_bound w) (norm_nonneg _) zero_le_one
  nlinarith [mul_le_mul_of_nonneg_left h₁ (norm_nonneg (z - w)),
    mul_le_mul_of_nonneg_left h₂ (norm_nonneg (z - w))]

theorem spin_cont : Continuous spin := by
  apply LipschitzWith.continuous (K := 3)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro z w
  simpa [dist_eq_norm] using spin_lip z w

theorem spin_secant {p q : ℂ} (hpq : q ≠ p) (z : ℂ) :
    (spin (q-z) - spin (p-z)) / conj (q-p) =
       code (q-p) * (code (q-z) + code (p-z)) - code (q-z) * code (p-z) := by
  have hn : conj (q-p) ≠ 0 := by simpa only [map_ne_zero] using sub_ne_zero.mpr hpq
  rw [spin_sub, sub_sub_sub_cancel_right, div_eq_iff hn]
  linear_combination -(code (q-z) + code (p-z)) * code_cancel (q-p)

theorem spin_secant_bound {p q : ℂ} (hpq : q ≠ p) (z : ℂ) :
    ‖(spin (q-z) - spin (p-z)) / conj (q-p)‖ ≤ 3 := by
  rw [norm_div, norm_conj, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hpq))]
  simpa using spin_lip (q-z) (p-z)

end BandGap

end Directions
