module

public import Directions.Rigidity.BandGapBalanceLinear

/-!
# Monotone interpolation of a power law from a dense scaling group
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

theorem dense_below {D : Set ℝ} (hd : Dense D) (hl : a < Real.exp (β*x)) :
    ∃ y ∈ D, y < x ∧ a < Real.exp (β*y) := by
  have hc : Continuous (fun z : ℝ => Real.exp (β*z)) := by fun_prop
  obtain ⟨δ,hδ,ht⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x))
    _ (sub_pos.mpr hl)
  obtain ⟨y,hy,h₁,h₂⟩ := hd.exists_between (show x-δ < x by linarith)
  have he := ht (x := y) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq,abs_lt] at he
  exact ⟨y,hy,h₂,by linarith⟩

theorem dense_above {D : Set ℝ} (hd : Dense D) (hl : Real.exp (β*x) < a) :
    ∃ y ∈ D, x < y ∧ Real.exp (β*y) < a := by
  have hc : Continuous (fun z : ℝ => Real.exp (β*z)) := by fun_prop
  obtain ⟨δ,hδ,ht⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x))
    _ (sub_pos.mpr hl)
  obtain ⟨y,hy,h₁,h₂⟩ := hd.exists_between (show x < x+δ by linarith)
  have he := ht (x := y) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq,abs_lt] at he
  exact ⟨y,hy,h₁,by linarith⟩

theorem interpolate_scale {D : Set ℝ} (hm : PositiveNear m) (hmono : Monotone m)
    (hd : Dense D) (hscale : ∀ x ∈ D, Scale m x (β*x)) (x : ℝ) :
    Scale m x (β*x) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    obtain ⟨y,hy,hyx,hb⟩ := dense_below hd ha
    filter_upwards [hm, self_mem_nhdsWithin, (hscale _ hy).eventually_const_lt hb] with r hr hr' he
    exact he.trans_le (div_le_div_of_nonneg_right
      (hmono (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hyx.le)
        (show 0 < r from hr').le)) hr.le)
  intro a ha
  obtain ⟨y,hy,hxy,hb⟩ := dense_above hd ha
  filter_upwards [hm, self_mem_nhdsWithin, (hscale _ hy).eventually_lt_const hb] with r hr hr' he
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (hmono (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxy.le)
      (show 0 < r from hr').le)) hr.le) he

end BandGap

end Directions
