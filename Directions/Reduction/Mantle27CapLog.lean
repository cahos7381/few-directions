module

public import Directions.Reduction.Mantle27Jump

/-!
# An integrable bound for logarithmic cross ratios
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

/-- An even integrable envelope for the bad part of a logarithmic cross ratio. -/
def capLog (a x : ℝ) := Real.log (1 + |a| / x^2)

theorem capLog_nonneg (a x : ℝ) : 0 ≤ capLog a x :=
  Real.log_nonneg (le_add_of_nonneg_right (by positivity))

theorem capLog_even (a x : ℝ) : capLog a (-x) = capLog a x := by
  simp only [capLog,neg_sq]

theorem capLog_measurable (a : ℝ) : Measurable (capLog a) :=
  Real.measurable_log.comp
    (measurable_const.add (measurable_const.div (measurable_id'.pow_const 2)))

theorem capLog_small {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    capLog 1 x ≤ Real.log 2 - 2 * Real.log x := by
  have h := hx.1
  have h₁ : 1 + |(1:ℝ)| / x^2 ≤ 2 / x^2 := by
    rw [abs_one,le_div_iff₀ (sq_pos_of_pos h),add_mul,one_mul,
      div_mul_cancel₀ _ (sq_pos_of_pos h).ne']
    nlinarith only [h,hx.2]
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_div two_ne_zero (sq_pos_of_pos h).ne',Real.log_pow,Nat.cast_ofNat] at h₂
  exact h₂

theorem capLog_large {x : ℝ} (hx : 1 < x) :
    capLog 1 x ≤ x ^ (-(2:ℝ)) := by
  have h := zero_lt_one.trans hx
  have hh : Real.log (1 + (x^2)⁻¹) ≤ 1 + (x^2)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [add_sub_cancel_left] at hh
  rw [capLog,abs_one,one_div,Real.rpow_neg h.le,Real.rpow_two]
  exact hh

theorem capLog_integrable_one : Integrable (capLog 1) := by
  have hi : IntegrableOn (capLog 1) (Ioc (0:ℝ) 1) := by
    have h₁ : Integrable (fun _ => Real.log 2) (volume.restrict (Ioc (0:ℝ) 1)) :=
      integrableOn_const
    have h₂ : Integrable Real.log (volume.restrict (Ioc (0:ℝ) 1)) :=
      intervalIntegral.intervalIntegrable_log'.1
    apply (h₁.sub' (h₂.const_mul 2)).mono' (capLog_measurable 1).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (capLog_nonneg _ _)]
    exact capLog_small ht
  have hj : IntegrableOn (capLog 1) (Ioi (1:ℝ)) := by
    have h₀ : Integrable (fun t : ℝ => t ^ (-(2:ℝ))) (volume.restrict (Ioi 1)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    apply h₀.mono' (capLog_measurable 1).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (capLog_nonneg _ _)]
    exact capLog_large ht
  have hpos := hi.union hj
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at hpos
  have hneg := hpos.comp_neg
  simp only [neg_Ioi,neg_zero,capLog_even] at hneg
  refine (hpos.union hneg).integrable_of_forall_notMem_eq_zero ?_
  intro t ht
  have h : t = 0 := le_antisymm
    (le_of_not_gt fun h => ht (Or.inl h)) (le_of_not_gt fun h => ht (Or.inr h))
  simp [h,capLog]

theorem capLog_scale (a x : ℝ) :
    capLog a x = capLog 1 (x / Real.sqrt |a|) := by
  simp only [capLog,abs_one,div_pow,Real.sq_sqrt (abs_nonneg a),one_div,inv_div]

theorem capLog_integrable (a : ℝ) : Integrable (capLog a) := by
  by_cases ha : a = 0
  · unfold capLog
    simp [ha]
  have h₀ := (Real.sqrt_pos.mpr (abs_pos.mpr ha)).ne'
  exact (capLog_integrable_one.comp_div h₀).congr
    (ae_of_all _ fun x => (capLog_scale a x).symm)

def capMass := ∫ x, capLog 1 x

theorem capMass_nonneg : 0 ≤ capMass :=
  integral_nonneg (capLog_nonneg 1)

theorem capLog_integral (a : ℝ) :
    (∫ x, capLog a x) = Real.sqrt |a| * capMass := by
  simp_rw [capLog_scale a]
  rw [Measure.integral_comp_div,smul_eq_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  rfl

private theorem capLog_ratio_order {u v : ℝ} (hu : u ≠ 0)
    (h : |u| ≤ |v|) (a : ℝ) :
    Real.log (1 + a / (u*v)) ≤ capLog a u := by
  by_cases h₀ : 1 + a / (u*v) = 0
  · rw [h₀,Real.log_zero]
    exact capLog_nonneg _ _
  rw [← Real.log_abs]
  apply Real.log_le_log (abs_pos.mpr h₀)
  refine (abs_add_le _ _).trans ?_
  rw [abs_one,abs_div,abs_mul]
  apply add_le_add_right
  have h₁ : u^2 ≤ |u| * |v| := by
    rw [← sq_abs,sq]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  exact div_le_div_of_nonneg_left (abs_nonneg a) (sq_pos_of_ne_zero hu) h₁

theorem capLog_ratio {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (a : ℝ) :
    Real.log (1 + a / (u*v)) ≤ capLog a u + capLog a v := by
  rcases le_total |u| |v| with h|h
  · exact (capLog_ratio_order hu h a).trans (le_add_of_nonneg_right (capLog_nonneg _ _))
  rw [mul_comm u v]
  exact (capLog_ratio_order hv h a).trans (le_add_of_nonneg_left (capLog_nonneg _ _))

end Directions.Mantle
