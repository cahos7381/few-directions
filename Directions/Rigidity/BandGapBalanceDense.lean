module

public import Directions.Rigidity.BandGapBalanceGroup

/-!
# An uncountable collection of side reversals produces a dense additive group
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {γ : Measure ℝ} {v w r s t u β c : ℝ}

variable {x y z a b : ℝ} {m g : ℝ → ℝ}

theorem dense_scales (hm : PositiveNear m) (hr : ¬ (Reflections m g).Countable) :
    Dense (↑(scaleGroup hm g) : Set ℝ) := by
  apply AddSubgroup.dense_of_not_isolated_zero
  intro ε he
  by_contra h
  have ho := opposed_countable (fun x r => x ∈ Reflections m g ∧ r < ε) (by
    intro x y hxy hx hy
    exact h ⟨y-x,difference_in_group hm hy.1 hx.1,sub_pos.mpr hxy,hx.2⟩)
  refine hr (ho.mono ?_)
  intro x hx
  exact mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨ε,he,fun r hr' => ⟨hx,hr'.2⟩⟩

theorem scale_mono (hm : PositiveNear m) (hmono : Monotone m)
    (hx : Scale m x a) (hy : Scale m y b) (hxy : x ≤ y) : a ≤ b := by
  apply Real.exp_le_exp.mp
  refine le_of_tendsto_of_tendsto hx hy ?_
  filter_upwards [hm, self_mem_nhdsWithin] with r hr hr'
  exact div_le_div_of_nonneg_right (hmono
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxy)
      (show 0 < r from hr').le)) hr.le

theorem scale_multiple (hm : PositiveNear m) (hx : Scale m x a) (n : ℤ) :
    Scale m (n*x) (n*a) := by
  induction n using Int.induction_on with
  | zero => simpa using scale_zero hm
  | succ i ih =>
    simp only [Int.cast_add, Int.cast_one, add_mul, one_mul]
    exact scale_add hm ih hx
  | pred i ih =>
    simp only [Int.cast_sub, Int.cast_one, sub_mul, one_mul]
    exact scale_add hm ih (scale_neg hx)

end BandGap

end Directions
