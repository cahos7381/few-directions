module

public import Directions.Reduction.Mantle27Disk

/-!
# Holomorphic continuation of the polynomial density field
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {R x : ℝ}

private def mixedField (R : ℝ) (n j : ℕ) (x : ℝ) :=
  ∫ y, Real.log (x-y) * (y^n * (y-x)^j) ∂intervalCap R

private theorem mixed_integrable (hR : 0 ≤ R) (x : ℝ) (n j : ℕ) :
    Integrable (fun y => Real.log (x-y) * (y^n * (y-x)^j)) (intervalCap R) := by
  have h : IntervalIntegrable Real.log volume (x- -R) (x-R) :=
    intervalIntegral.intervalIntegrable_log'
  have h₀ := h.comp_sub_left x
  rw [sub_sub_cancel,sub_sub_cancel] at h₀
  have h₁ : Continuous (fun y : ℝ => y^n * (y-x)^j) := by fun_prop
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_self hR)).mp
    (h₀.mul_continuousOn h₁.continuousOn)

private theorem mixed_step (hR : 0 ≤ R) (n j : ℕ) (x : ℝ) :
    mixedField R (n+1) j x =
      mixedField R n (j+1) x + x * mixedField R n j x := by
  unfold mixedField
  rw [← integral_const_mul,← integral_add (mixed_integrable hR x n (j+1))
    ((mixed_integrable hR x n j).const_mul x)]
  congr 1
  ext y
  ring

private theorem mixed_extension (R : ℝ) (n j : ℕ) :
    DiskField R (mixedField R n j) := by
  induction n generalizing j with
  | zero =>
    have hp := diskField_primitive (R := R) j (a := 1) (by norm_num)
    have hm := diskField_primitive (R := R) j (a := -1) (by norm_num)
    apply (hm.sub ((DiskField.const R ((-1:ℝ)^(j+1))).mul hp)).congr
    intro x hx
    simp only [mixedField,one_mul,pow_zero,neg_one_mul,← sub_eq_add_neg]
    exact (shifted_log_power hx j).symm
  | succ n ih =>
    exact ((ih (j+1)).add ((DiskField.coordinate R).mul (ih j))).congr
      fun x hx => (mixed_step ((abs_nonneg x).trans hx.le) n j x).symm

theorem polyField_disk (R : ℝ) (p : Polynomial ℝ) : DiskField R (polyField R p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    apply (hp.add hq).congr
    intro x hx
    have hR := (abs_nonneg x).trans hx.le
    simp only [polyField,logPotential,Polynomial.eval_add,mul_add]
    exact (integral_add (poly_log_integrable hR p x) (poly_log_integrable hR q x)).symm
  | monomial n a =>
    apply ((DiskField.const R a).mul (mixed_extension R n 0)).congr
    intro x _
    simp only [mixedField,pow_zero,mul_one,polyField,logPotential,Polynomial.eval_monomial]
    rw [← integral_const_mul]
    congr 1
    ext y
    ring

theorem DiskField.continuousOn {f : ℝ → ℝ} (hf : DiskField R f)
    {T : ℝ} (ht : T < R) : ContinuousOn f (Icc (-T) T) := by
  obtain ⟨F,h,_,he⟩ := hf
  have hm : MapsTo Complex.ofReal (Icc (-T) T) (Metric.ball 0 R) := by
    intro y hy
    simpa using (abs_le.mpr hy).trans_lt ht
  have h₀ := h.continuousOn.comp Complex.continuous_ofReal.continuousOn hm
  refine (Complex.continuous_re.comp_continuousOn h₀).congr ?_
  intro y hy
  change f y = (F y).re
  rw [he y ((abs_le.mpr hy).trans_lt ht),Complex.ofReal_re]

theorem polyField_bound (p : Polynomial ℝ) {T : ℝ} (ht : T < R) :
    ∃ C : ℝ, ∀ x : ℝ, |x| ≤ T → ‖polyField R p x‖ ≤ C := by
  obtain ⟨C,h⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((polyField_disk R p).continuousOn ht)
  exact ⟨C,fun x hx => h x (abs_le.mp hx)⟩

theorem polyField_measurable (R : ℝ) (p : Polynomial ℝ) : Measurable (polyField R p) :=
  logPotential_measurable (intervalCap R) p.continuous.measurable

end Directions.Mantle
