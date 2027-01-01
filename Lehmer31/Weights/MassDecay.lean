/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Weights.MassExtension

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace MeasureGrowth

/-! A pointwise estimate for the sum of two Gaussian weights, one
for each possible value of a single binary digit. -/

open Complex

def damp (m : ℝ) : ℝ := Real.exp (-(m-1)/4)
def rate (m : ℝ) : ℝ := (Real.exp 2 + damp m)/(Real.exp 2 + 1)

theorem damp_pos (m : ℝ) : 0 < damp m := Real.exp_pos _

theorem rate_pos (m : ℝ) : 0 < rate m := by unfold rate damp; positivity

theorem damp_lt {m : ℝ} (hm : 1<m) : damp m < 1 :=
  Real.exp_lt_one_iff.mpr (by linarith)

theorem rate_lt {m : ℝ} (hm : 1<m) : rate m < 1 := by
  unfold rate
  rw [div_lt_one (by positivity)]
  linarith [damp_lt hm]

theorem rate_anti : Antitone rate := by
  intro u v h
  unfold rate
  exact div_le_div_of_nonneg_right (add_le_add_right
    (Real.exp_le_exp.mpr (by linarith : -(v-1)/4 ≤ -(u-1)/4)) _) (by positivity)

theorem discount_pair {m a b : ℝ} (hm : 1<m) (h : a≤Real.exp 2*b) :
    a + damp m*b ≤ rate m*(a+b) := by
  have hh := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (damp_lt hm).le)
  unfold rate
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

namespace Expansion

variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℝ} (D : Expansion V m)

def weight (x : V) : ℝ := Real.exp (-D.E x / (m-1))

theorem weight_pos (x : V) : 0<D.weight x := Real.exp_pos _

theorem weight_origin : D.weight 0 = 1 := by simp [weight,D.origin]

theorem weight_le (hm : 1<m) (x : V) : D.weight x ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (D.nonneg _))
    (sub_nonneg.mpr hm.le))

theorem decreases (hm : 1<m) (x : V) : D.weight (D.T x) ≤ D.weight x := by
  unfold weight
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by linarith)
  rw [D.defect]
  linarith [normSq_nonneg (D.L x)]

theorem distant (hm : 1<m) (x : V) (hx : (m-1)^2 ≤ 4*((D.L x).re)^2) :
    D.weight (D.T x) ≤ damp m * D.weight x := by
  unfold weight damp
  rw [←Real.exp_add,Real.exp_le_exp,D.defect]
  have h₀ := sub_pos.mpr hm
  field_simp
  rw [normSq_apply]
  nlinarith [sq_nonneg (D.L x).im]

theorem translated (x : V) :
    (D.L (x+D.w)).re = (D.L x).re + (m-1) := by rw [map_add,D.value,add_re,ofReal_re]

theorem step_value (x : V) : D.E (x+D.w) = D.E x + (m-1) + 2*(D.L x).re := by
  simpa using D.shift x 1

theorem comparability (hm : 1<m) {x y : V} (h : D.E y ≤ D.E x + 2*(m-1)) :
    D.weight x ≤ Real.exp 2 * D.weight y := by
  unfold weight
  rw [←Real.exp_add,Real.exp_le_exp]
  have h₀ := sub_pos.mpr hm
  field_simp
  linarith

theorem pair (hm : 1<m) (x : V) :
    D.weight (D.T x) + D.weight (D.T (x+D.w)) ≤
      rate m * (D.weight x + D.weight (x+D.w)) := by
  have ht := D.translated x
  have he := D.step_value x
  by_cases hx : (m-1)^2 ≤ 4*((D.L x).re)^2
  · by_cases hy : (m-1)^2 ≤ 4*((D.L (x+D.w)).re)^2
    · have hρ : damp m ≤ rate m := by
        unfold rate
        rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_nonneg (Real.exp_pos 2).le (sub_nonneg.mpr (damp_lt hm).le)]
      calc
        _ ≤ damp m * D.weight x + damp m * D.weight (x+D.w) :=
          add_le_add (D.distant hm _ hx) (D.distant hm _ hy)
        _ ≤ _ := by
          rw [←mul_add]
          exact mul_le_mul_of_nonneg_right hρ (add_nonneg (D.weight_pos _).le (D.weight_pos _).le)
    have h₁ : -(m-1) < 2*(D.L (x+D.w)).re := by
      by_contra! hh
      nlinarith [sq_nonneg (m-1+2*(D.L (x+D.w)).re)]
    rw [add_comm,add_comm (D.weight x)]
    exact (add_le_add (D.decreases hm _) (D.distant hm _ hx)).trans
      (discount_pair hm (D.comparability hm (by linarith)))
  have h₁ : 2*(D.L x).re < m-1 := by
    by_contra! hh
    nlinarith
  have h₂ : -(m-1) < 2*(D.L x).re := by
    by_contra! hh
    nlinarith
  have hy : (m-1)^2 ≤ 4*((D.L (x+D.w)).re)^2 := by
    nlinarith
  exact (add_le_add (D.decreases hm _) (D.distant hm _ hy)).trans
    (discount_pair hm (D.comparability hm (by linarith)))

end Expansion

end MeasureGrowth

end Directions.Critical
