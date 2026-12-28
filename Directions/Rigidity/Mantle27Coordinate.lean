module

public import Directions.Rigidity.Mantle27Push

/-!
# Masked real projections and supported integrals
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Plex
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {A D S T : Set ℂ} {s b L : ℝ}
  {f g : ℂ → ℝ} {u v : ℝ → ℝ} {F : ℂ → ℂ}

def realCoord (s : ℝ) (p : ℂ) := p.re*s-p.im

theorem realCoord_continuous (s : ℝ) : Continuous (realCoord s) := by
  unfold realCoord
  fun_prop

theorem realCoord_log (s : ℝ) (p q : ℂ) :
    logDistance (project s) p q = logPair (realCoord s p) (realCoord s q) := by
  rw [logDistance,project_horizontal,project_horizontal,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,Real.log_abs]
  rfl

def coordMask (μ : Measure ℂ) (s : ℝ) (A : Set ℂ) :=
  (μ.restrict A).map (realCoord s)

instance : IsFiniteMeasure (coordMask μ s A) := by unfold coordMask; infer_instance

omit [IsFiniteMeasure μ] in
theorem coordMask_mono (h : A ⊆ D) : coordMask μ s A ≤ coordMask μ s D :=
  Measure.map_mono (Measure.restrict_mono_set _ h) (realCoord_continuous s).measurable

omit [IsFiniteMeasure μ] in
theorem coordMask_size (μ : Measure ℂ) (s : ℝ) (A : Set ℂ) :
    (coordMask μ s A).real univ = μ.real A := by
  simp [coordMask,measureReal_def,Measure.map_apply (realCoord_continuous s).measurable]

omit [IsFiniteMeasure μ] in
theorem coordMask_split (hA : MeasurableSet A) (ha : A ⊆ D) :
    coordMask μ s (D \ A) + coordMask μ s A = coordMask μ s D := by
  unfold coordMask
  rw [← Measure.map_add _ _ (realCoord_continuous s).measurable,
    ← Measure.restrict_union disjoint_sdiff_left hA,sdiff_union_of_subset ha]

omit [IsFiniteMeasure μ] in
theorem integral_supported {w : ℂ → ℝ} (hf : f =ᵐ[μ] A.indicator f) (hA : MeasurableSet A) :
    (∫ x, w x*f x ∂μ) = ∫ x in A, w x*f x ∂μ := by
  rw [← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  rw [hx,indicator_mul_right]

omit [IsFiniteMeasure μ] in
theorem Projects.support_integral (h : Projects (μ.restrict A) (realCoord s) f u)
    (hf : f =ᵐ[μ] A.indicator f) (hA : MeasurableSet A)
    (hv : Measurable v) (hi : Integrable v (coordMask μ s A)) :
    (∫ x, v (realCoord s x)*f x ∂μ) = ∫ y, v y*u y ∂coordMask μ s A := by
  rw [integral_supported hf hA]
  exact h _ hv hi

omit [IsFiniteMeasure μ] in
theorem mark_supported (μ : Measure ℂ) (A : Set ℂ) : mark A =ᵐ[μ] A.indicator (mark A) :=
  ae_of_all _ fun x => by by_cases h : x ∈ A <;> simp [h,mark]

omit [IsFiniteMeasure μ] in
theorem mark_projects (μ : Measure ℂ) (hA : MeasurableSet A) (s : ℝ) :
    Projects (μ.restrict A) (realCoord s) (mark A) 1 := by
  intro w hw _
  simp only [Pi.one_apply,mul_one]
  rw [integral_map (realCoord_continuous s).measurable.aemeasurable hw.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hA] with x hx
  simp [mark,hx]

omit [IsFiniteMeasure μ] in
theorem fraction_one {X : Type*} [MeasurableSpace X] (μ : Measure X) : Fraction μ (fun _ => 1) :=
  ⟨measurable_const,ae_of_all _ fun _ => ⟨zero_le_one,le_rfl⟩⟩

end Directions.Mantle
