module

public import Directions.Rigidity.Mantle27CostMotion

/-!
# Restoring all removed fibres at the target proportion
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

omit [IsFiniteMeasure μ] in
theorem constant_projects_iff (hf : Fraction (μ.restrict A) f) :
    Projects (μ.restrict A) (realCoord s) f (fun _ => r) ↔
      ∀ v : ℝ → ℝ, Measurable v → Integrable v (coordMask μ s A) →
        (∫ x in A, v (realCoord s x)*(f x-r) ∂μ) = 0 := by
  unfold Projects
  apply forall_congr'
  intro v
  apply forall_congr'
  intro hv
  apply forall_congr'
  intro hi
  have hπ : AEMeasurable (realCoord s) (μ.restrict A) := (realCoord_continuous s).measurable.aemeasurable
  have hx : Integrable (fun x => v (realCoord s x)) (μ.restrict A) := (integrable_map_measure hv.aestronglyMeasurable hπ).mp
    (show Integrable v ((μ.restrict A).map (realCoord s)) from hi)
  simp only [mul_sub]
  rw [integral_map hπ (hv.mul_const r).aestronglyMeasurable,
    integral_sub (hf.box.integrable_prod hx) (hx.mul_const r),sub_eq_zero]

def restored (A C : Set ℂ) (r : ℝ) (f : ℂ → ℝ) :=
  A.indicator (C.piecewise (fun _ => r) f)

omit [IsFiniteMeasure μ] in
theorem restored_valid (hA : MeasurableSet A) (hC : MeasurableSet C)
    (hf : Fraction μ f) (hr : r ∈ Icc (0:ℝ) 1) :
    Fraction μ (restored A C r f) ∧ restored A C r f ≤ᵐ[μ] mark A := by
  have h : Fraction (μ.restrict A) (C.piecewise (fun _ => r) f) := by
    refine ⟨measurable_const.piecewise hC hf.measurable,?_⟩
    filter_upwards [ae_restrict_of_ae hf.valid] with x hx
    by_cases hc : x ∈ C <;> simp [hc,hr,hx]
  exact ⟨h.extend hA,h.extend_le hA⟩

omit [IsFiniteMeasure μ] in
theorem restored_gap (hf : Fraction μ f) (he : f ≤ᵐ[μ] mark (A \ C))
    (hr : r ∈ Icc (0:ℝ) 1) :
    (fun x => |restored A C r f x - f x|) ≤ᵐ[μ] mark C := by
  filter_upwards [hf.valid,he] with x hx h
  by_cases hc : x ∈ C
  · have h₀ : f x = 0 := le_antisymm (by simpa [mark,hc] using h) hx.1
    by_cases ha : x ∈ A <;> simp [restored,mark,hc,h₀,ha,abs_of_nonneg hr.1,hr.2]
  by_cases ha : x ∈ A
  · simp [restored,mark,hc,ha]
  have h₀ : f x = 0 := le_antisymm (by simpa [mark,ha] using h) hx.1
  simp [restored,mark,hc,ha,h₀]

omit [IsFiniteMeasure μ] in
theorem Projects.restore (h : Projects (μ.restrict (A \ C)) (realCoord s) f (fun _ => r))
    (hA : MeasurableSet A) (hC : MeasurableSet C) (hf : Fraction μ f)
    (hr : r ∈ Icc (0:ℝ) 1) :
    Projects (μ.restrict A) (realCoord s) (restored A C r f) (fun _ => r) := by
  rw [constant_projects_iff ((restored_valid hA hC hf hr).1.restrict A)]
  rw [constant_projects_iff (hf.restrict _)] at h
  intro v hv hi
  refine Eq.trans ?_ (h v hv (hi.mono_measure (coordMask_mono sdiff_subset)))
  rw [← integral_indicator hA,← integral_indicator (hA.diff hC)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  by_cases ha : x ∈ A <;> by_cases hc : x ∈ C <;> simp [ha,hc,restored]

end Directions.Mantle
