module

public import Directions.Rigidity.Mantle27DenseDelete

/-!
# Testing changes of the projected mask against their own sign
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Plex
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {A D S T : Set ℂ} {s b L : ℝ}
  {f g : ℂ → ℝ} {u v : ℝ → ℝ} {F : ℂ → ℂ}
variable {C : Set ℂ} {r : ℝ}
variable {P : (ℂ → ℝ) → (ℂ → ℝ) → ℝ} {ε : ℝ}

open scoped symmDiff

theorem Box.set_gap (hf : Box μ f) (hA : MeasurableSet A) (hD : MeasurableSet D) :
    |(∫ x in D, f x ∂μ)-(∫ x in A, f x ∂μ)| ≤ μ.real (A ∆ D) := by
  have hi := Integrable.of_bound hf.measurable.aestronglyMeasurable 1 hf.bound
  rw [← Real.norm_eq_abs,← integral_indicator hA,← integral_indicator hD,
    ← integral_sub (hi.indicator hD) (hi.indicator hA),← mark_mass μ (hA.symmDiff hD)]
  apply norm_integral_le_of_norm_le (fraction_mark (hA.symmDiff hD)).integrable
  filter_upwards [hf.bound] with x hx
  rw [Real.norm_eq_abs] at hx
  by_cases ha : x ∈ A <;> by_cases hd : x ∈ D <;>
    simp [mem_symmDiff,mark,ha,hd,hx]

def fibreSign (u : ℝ → ℝ) (r y : ℝ) := if r ≤ u y then (1:ℝ) else -1

theorem fibreSign_mul (u : ℝ → ℝ) (r y : ℝ) :
    fibreSign u r y*(u y-r) = |u y-r| := by
  unfold fibreSign
  split
  next h => rw [one_mul,abs_of_nonneg (sub_nonneg.mpr h)]
  next h => rw [neg_one_mul,abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]

theorem fibreSign_box {ν : Measure ℝ} (hu : Fraction ν u) (r : ℝ) :
    Box ν (fibreSign u r) := by
  refine ⟨Measurable.ite (measurableSet_le measurable_const hu.measurable)
    measurable_const measurable_const,ae_of_all _ fun y => ?_⟩
  unfold fibreSign
  split <;> simp

theorem Projects.centered (h : Projects (μ.restrict D) (realCoord s) f u)
    (hf : Fraction μ f) (hu : Fraction (coordMask μ s D) u)
    (hv : Box (coordMask μ s D) v) (r : ℝ) :
    (∫ x in D, v (realCoord s x)*(f x-r) ∂μ) =
    ∫ y, v y*(u y-r) ∂coordMask μ s D := by
  have hi := Integrable.of_bound hv.measurable.aestronglyMeasurable 1 hv.bound
  have hm := (realCoord_continuous s).measurable
  have ih : Integrable (fun x => v (realCoord s x)) (μ.restrict D) :=
    (integrable_map_measure hv.measurable.aestronglyMeasurable hm.aemeasurable).mp hi
  simp only [mul_sub]
  rw [integral_sub ((hf.restrict D).box.integrable_prod ih) (ih.mul_const r),
    integral_sub (hu.box.integrable_prod hi) (hi.mul_const r),h _ hv.measurable hi,
    integral_mul_const,integral_mul_const]
  unfold coordMask
  rw [integral_map hm.aemeasurable hv.measurable.aestronglyMeasurable]

theorem Projects.mask_gap (h : Projects (μ.restrict A) (realCoord s) f (fun _ => r))
    (h' : Projects (μ.restrict D) (realCoord s) f u)
    (hA : MeasurableSet A) (hD : MeasurableSet D)
    (hf : Fraction μ f) (hu : Fraction (coordMask μ s D) u) (hr : r ∈ Icc (0:ℝ) 1) :
    (∫ y, |u y-r| ∂coordMask μ s D) ≤ μ.real (A ∆ D) := by
  have hv := fibreSign_box hu r
  have he := h'.centered hf hu hv r
  simp_rw [fibreSign_mul] at he
  have hr₀ : Fraction μ (fun _ => r) := ⟨measurable_const,ae_of_all _ fun _ => hr⟩
  have hb : Box μ (fun x => fibreSign u r (realCoord s x)*(f x-r)) := by
    refine ⟨(hv.measurable.comp (realCoord_continuous s).measurable).mul
      (hf.measurable.sub measurable_const),?_⟩
    filter_upwards [(hr₀.diff hf).bound] with x hx
    unfold fibreSign
    split <;> simpa [abs_sub_comm] using hx
  have hh := hb.set_gap hA hD
  have hm := (constant_projects_iff (hf.restrict A)).mp h (fibreSign u r) hv.measurable
    (Integrable.of_bound hv.measurable.aestronglyMeasurable 1
      (ae_of_all _ fun y => by unfold fibreSign; split <;> simp))
  rw [hm,sub_zero,he] at hh
  exact (le_abs_self _).trans hh

end Directions.Mantle
