module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The logarithmic normal kernel as a mixture of centered intervals
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


open Real

/-- At zero we assign the value zero. Slopes with an atom at the
evaluation point will always be excluded. -/
def slopeKernel (h x : ℝ) := log (1+(h/x)^2)/(2*π*h)

def boxKernel (r x : ℝ) := if |x| ≤ r then (2*r)⁻¹ else 0

abbrev radii : Measure ℝ := volume.restrict (Ioi 0)

def radiusDensity (r : ℝ) := (2/π)*(1+r^2)⁻¹

def radiusPrimitive (h r : ℝ) := -log (1+(r⁻¹)^2)/(2*π*h)

variable {h r a x : ℝ}

theorem slopeKernel_nonneg (hh : 0 < h) (x : ℝ) : 0 ≤ slopeKernel h x :=
  div_nonneg (log_nonneg (le_add_of_nonneg_right (sq_nonneg _))) (by positivity)

theorem boxKernel_nonneg (r x : ℝ) : 0 ≤ boxKernel r x := by
  unfold boxKernel
  split
  next h => have := (abs_nonneg x).trans h; positivity
  exact le_rfl

theorem radiusDensity_nonneg (r : ℝ) : 0 ≤ radiusDensity r := by
  unfold radiusDensity
  positivity

theorem radiusDensity_integrable : Integrable radiusDensity radii :=
  (integrable_inv_one_add_sq.const_mul _).integrableOn

theorem radiusDensity_integral : (∫ r, radiusDensity r ∂radii) = 1 := by
  unfold radii radiusDensity
  rw [integral_const_mul,integral_Ioi_inv_one_add_sq,arctan_zero,sub_zero]
  field_simp

theorem radiusPrimitive_deriv (hh : 0 < h) (hr : 0 < r) :
    HasDerivAt (radiusPrimitive h) (radiusDensity r * (2*(h*r))⁻¹) r := by
  have hd := (((((hasDerivAt_id' r).inv hr.ne').pow 2).const_add 1).log
    (by change 1 + (r⁻¹)^2 ≠ 0; positivity)).neg.div_const (2*π*h)
  convert hd using 1 <;> try rfl
  simp only [radiusDensity,Pi.pow_apply,Pi.inv_apply,inv_pow]
  rw [show 1 + (r^2)⁻¹ = (1+r^2)/r^2 by field_simp; ring]
  field_simp
  ring

theorem radiusPrimitive_zero (h : ℝ) : Tendsto (radiusPrimitive h) atTop (𝓝 0) := by
  have hd := ((tendsto_const_nhds (x := (1:ℝ))).add
    (tendsto_inv_atTop_zero.pow 2)).log (by norm_num)
  unfold radiusPrimitive
  simpa using hd.neg.div_const (2*π*h)

theorem radiusTail (hh : 0 < h) (ha : 0 < a) :
    (∫ r in Ioi a, radiusDensity r * (2*(h*r))⁻¹) = -radiusPrimitive h a := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun r hr => radiusPrimitive_deriv hh (ha.trans_le hr)) _ (radiusPrimitive_zero h),zero_sub]
  intro r hr
  have : 0 < r := ha.trans hr
  exact mul_nonneg (radiusDensity_nonneg r) (by positivity)

theorem slopeKernel_mixture (hh : 0 < h) (hx : x ≠ 0) :
    (∫ r, radiusDensity r * boxKernel (h*r) x ∂radii) = slopeKernel h x := by
  have hp := div_pos (abs_pos.mpr hx) hh
  have hi : (fun r => radiusDensity r * boxKernel (h*r) x) =
      (Ici (|x|/h)).indicator (fun r => radiusDensity r * (2*(h*r))⁻¹) := by
    ext r
    simp [boxKernel,indicator,div_le_iff₀ hh,mul_comm r h]
  rw [hi,integral_indicator measurableSet_Ici,radii,Measure.restrict_restrict measurableSet_Ici,
    inter_eq_left.mpr (Ici_subset_Ioi.mpr hp),← setIntegral_congr_set Ioi_ae_eq_Ici,radiusTail hh hp]
  rw [radiusPrimitive,slopeKernel,inv_div,div_pow,div_pow,sq_abs]
  ring

end Directions.Mantle
