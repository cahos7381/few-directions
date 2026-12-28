module

public import Directions.Occupancy.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Counting small distances by integration in the radius
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Frost

open MeasureTheory Filter
open scoped Classical Topology
variable {X : Type*} {C α r t : ℝ}

/-- Positive part of the error when replacing log d by log (max r d). -/
def cutoff (r d : ℝ) := Real.log (max r d) - Real.log d

def band (d : X → ℝ) (p : X × ℝ) : ℝ := if d p.1 < p.2 then p.2⁻¹ else 0

theorem cutoff_nonneg {d : ℝ} (hd : 0<d) : 0≤cutoff r d :=
  sub_nonneg.mpr (Real.log_le_log hd (le_max_right ..))

theorem radial_integral (hr : 0<r) (ha : 0<α) :
    (∫ t : ℝ in Set.Ioc 0 r, t^(α-1)) = r^α/α := by
  rw [← intervalIntegral.integral_of_le hr.le,integral_rpow (Or.inl (by linarith)),
    sub_add_cancel,Real.zero_rpow ha.ne',sub_zero]

theorem radial_integrable (hr : 0<r) (ha : 0<α) :
    IntegrableOn (fun t : ℝ => t^(α-1)) (Set.Ioc 0 r) := by
  by_contra h
  have hi := radial_integral hr ha
  rw [integral_undef h] at hi
  exact (by positivity : 0<r^α/α).ne hi

theorem band_integral {d : X → ℝ} {x : X} (hx : 0<d x) (hr : 0<r) :
    (∫ t : ℝ in Set.Ioc 0 r, band d (x,t)) = cutoff r (d x) := by
  have he : (fun t : ℝ => band d (x,t)) =
      (Set.Ioi (d x)).indicator (fun t => t⁻¹) := by
    ext t
    simp [Set.indicator,band]
  rw [he,setIntegral_indicator measurableSet_Ioi,Set.Ioc_inter_Ioi,max_eq_right hx.le,cutoff]
  rcases le_total r (d x) with h|h
  · rw [Set.Ioc_eq_empty_of_le h,max_eq_right h]
    simp
  have hn : 0 ∉ Set.uIcc (d x) r := by rw [Set.uIcc_of_le h];exact fun he => hx.not_ge he.1
  rw [max_eq_left h,←intervalIntegral.integral_of_le h,integral_inv hn,Real.log_div hr.ne' hx.ne']

variable [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {d : X → ℝ}

/-- A small-ball estimate for an arbitrary measurable distance function. -/
def SmallBalls (μ : Measure X) (d : X → ℝ) (C α : ℝ) : Prop :=
  ∀ t : ℝ, 0<t → μ.real {x | d x < t} ≤ C*t^α

theorem band_measurable (hd : Measurable d) : Measurable (band d) :=
  Measurable.ite (measurableSet_lt (hd.comp measurable_fst) measurable_snd)
    measurable_snd.inv measurable_const

theorem band_slice (hd : Measurable d) (t : ℝ) :
    Integrable (fun x => band d (x,t)) μ ∧
      (∫ x, band d (x,t) ∂μ) = μ.real {x | d x < t} * t⁻¹ := by
  have he : (fun x => band d (x,t)) = {x | d x < t}.indicator (fun _ => t⁻¹) := by
    ext x
    simp [Set.indicator,band]
  have hs := measurableSet_lt hd (measurable_const (a:=t))
  rw [he,integral_indicator_const _ hs,smul_eq_mul]
  exact ⟨(integrable_const _).indicator hs,rfl⟩

theorem band_estimate (hd : Measurable d) (hs : SmallBalls μ d C α) (ht : 0<t) :
    (∫ x, band d (x,t) ∂μ) ≤ C*t^(α-1) := by
  rw [(band_slice hd t).2,Real.rpow_sub_one ht.ne',←mul_div_assoc,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hs t ht) (by positivity)

theorem band_prod (hd : Measurable d) (hs : SmallBalls μ d C α)
    (ha : 0<α) (hr : 0<r) :
    Integrable (band d) (μ.prod (volume.restrict (Set.Ioc 0 r))) := by
  have h := (band_measurable hd).stronglyMeasurable
  rw [integrable_prod_iff' h.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun t => (band_slice hd t).1,?_⟩
  refine ((radial_integrable hr ha).const_mul C).mono'
    h.norm.integral_prod_left'.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have he (x : X) : ‖band d (x,t)‖ = band d (x,t) := by
    rw [Real.norm_eq_abs,abs_of_nonneg]
    exact iteInduction (fun _ => inv_nonneg.mpr ht.1.le) (fun _ => le_rfl)
  simp_rw [he]
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun x => norm_nonneg _ |>.trans_eq (he x))]
  exact band_estimate hd hs ht.1

/-- Sharp log truncation bound, valid even if the reference measure is atomic
away from distance zero and even when C is the total sample size times a constant. -/
theorem cutoff_control (hd : Measurable d) (hp : ∀ᵐ x ∂μ, 0<d x) (hs : SmallBalls μ d C α)
    (ha : 0<α) (hr : 0<r) :
    Integrable (fun x => cutoff r (d x)) μ ∧
    (∫ x, cutoff r (d x) ∂μ) ≤ C*(r^α/α) := by
  have hi := band_prod hd hs ha hr
  have he : (fun x => ∫ t : ℝ in Set.Ioc 0 r, band d (x,t)) =ᵐ[μ]
      fun x => cutoff r (d x) := hp.mono fun _ hx => band_integral hx hr
  refine ⟨hi.integral_prod_left.congr he,?_⟩
  rw [←integral_congr_ae he,←integral_prod _ hi,integral_prod_symm _ hi,
    ←radial_integral hr ha,←integral_const_mul]
  exact setIntegral_mono_on hi.integral_prod_right ((radial_integrable hr ha).const_mul C)
    measurableSet_Ioc (fun _ ht => band_estimate hd hs ht.1)

end Frost

end Directions
