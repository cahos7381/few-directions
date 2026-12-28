module

public import Directions.Occupancy.Count
public import Directions.Occupancy.Rigidity

/-!
# A Cartesian chart on the circle of directions

The vertical direction is the only omitted point. Slopes and negative
reciprocal slopes below will only be taken where the denominator is nonzero.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

def axis (x : ℝ) : ℂ := 1 + (x : ℂ) * I
def wrap (x : ℝ) : ℂ := code (axis x)
def chart (z : ℂ) : ℝ := z.im / (1 + z.re)

@[simp] theorem axis_re (x : ℝ) : (axis x).re = 1 := by simp [axis]
@[simp] theorem axis_im (x : ℝ) : (axis x).im = x := by simp [axis]

theorem axis_ne (x : ℝ) : axis x ≠ 0 := by
  intro he
  have := congrArg Complex.re he
  simp at this

theorem axis_conj (x : ℝ) : conj (axis x) = 1 - (x : ℂ) * I := by
  simp [axis, sub_eq_add_neg]

theorem code_eq_neg_one_iff {z : ℂ} (hz : z ≠ 0) :
    code z = -1 ↔ z.re = 0 := by
  rw [code, div_eq_iff (by simpa using hz), neg_one_mul]
  constructor
  · intro he
    have := congrArg Complex.re he
    simp only [neg_re, conj_re] at this
    linarith
  · intro hr
    apply Complex.ext <;> simp [hr]

theorem wrap_not_vertical (x : ℝ) : wrap x ≠ -1 := by
  rw [wrap, ne_eq, code_eq_neg_one_iff (axis_ne x), axis_re]
  exact one_ne_zero

theorem wrap_injective : Function.Injective wrap := by
  intro x y he
  obtain ⟨a, ha⟩ := (code_eq_iff (axis_ne x) (axis_ne y)).mp he
  have hr := congrArg Complex.re ha
  have hi := congrArg Complex.im ha
  simp [real_smul] at hr hi
  simpa [hr] using hi.symm

theorem code_norm {z : ℂ} (hz : z ≠ 0) : ‖code z‖ = 1 := by
  rw [code, norm_div, norm_conj, div_self (norm_ne_zero_iff.mpr hz)]

theorem wrap_norm (x : ℝ) : ‖wrap x‖ = 1 := code_norm (axis_ne _)

theorem wrap_slope {z : ℂ} (hr : z.re ≠ 0) : wrap (z.im / z.re) = code z := by
  rw [wrap, ← code_smul _ hr]
  congr 1
  apply Complex.ext <;> simp [real_smul, mul_div_cancel₀ _ hr]

theorem wrap_chart {z : ℂ} (hu : ‖z‖ = 1) (hz : z ≠ -1) : wrap (chart z) = z := by
  have hn : z + 1 ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_left h)
  have he : code (z + 1) = z := by
    rw [code, div_eq_iff (by simpa only [map_ne_zero] using hn), map_add, map_one, mul_add,
      unit_conj hu, mul_one, add_comm]
  have hr : (z + 1).re ≠ 0 := fun ht => hz (he.symm.trans ((code_eq_neg_one_iff hn).mpr ht))
  have ht := (wrap_slope hr).trans he
  simpa [chart, add_comm] using ht

theorem chart_slope {z : ℂ} (hr : z.re ≠ 0) : chart (code z) = z.im / z.re := by
  have hn : z ≠ 0 := fun he => hr (by simp [he])
  apply wrap_injective
  rw [wrap_chart (code_norm hn) (fun he => hr ((code_eq_neg_one_iff hn).mp he)), wrap_slope hr]

theorem chart_inverse_slope {z : ℂ} (hi : z.im ≠ 0) :
    chart (-code z) = -z.re / z.im := by
  have hr : (z * I).re ≠ 0 := by rwa [mul_I_re, neg_ne_zero]
  have he := chart_slope hr
  rwa [code_mul, code_unit norm_I, I_sq, mul_neg_one, mul_I_im, mul_I_re,
    div_neg, ← neg_div] at he

end Directions
