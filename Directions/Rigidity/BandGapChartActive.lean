module

public import Directions.Rigidity.BandGapQuantileExistence

/-!
# The real slope chart preserves the active angular measure away from the vertical atom
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal
open Wiring Wiring.Sectors

variable {Q : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {C α B : ℝ}
variable {γ : Measure ℝ} {κ : ℂ × ℝ → Measure ℂ} {p : ℂ}
variable {φ : ℕ → ℕ} {F : ℕ → PlaneMap}


def activeSlopes (μ Λ : Measure ℂ) := (active μ Λ).map chart

theorem wrap_measurable : Measurable wrap := by
  unfold wrap
  apply code_measurable.comp
  unfold Directions.axis
  fun_prop

theorem wrap_active (h : AngularControl Q μ Λ) :
    (activeSlopes μ Λ).map wrap = active μ Λ := by
  have := h.diffuse
  rw [activeSlopes,Measure.map_map wrap_measurable chart_measurable]
  suffices wrap ∘ chart =ᵐ[active μ Λ] id by rw [Measure.map_congr this,Measure.map_id]
  filter_upwards [h.unit,(active μ Λ).ae_ne (-1)] with d hd hne
  exact wrap_chart hd hne

theorem chart_diffuse (h : AngularControl Q μ Λ) : NullSingletonClass (activeSlopes μ Λ) := by
  refine ⟨fun v => ?_⟩
  have he := h.diffuse.measure_singleton (wrap v)
  rw [← wrap_active h,Measure.map_apply wrap_measurable (measurableSet_singleton _)] at he
  exact measure_mono_null (Set.singleton_subset_iff.mpr (Set.mem_singleton (wrap v))) he

theorem chart_finite (h : AngularControl Q μ Λ) : IsFiniteMeasure (activeSlopes μ Λ) := by
  have := h.finite
  unfold activeSlopes
  infer_instance

theorem chart_mass (h : AngularControl Q μ Λ) :
    1 ≤ (activeSlopes μ Λ).real Set.univ ∧ (activeSlopes μ Λ).real Set.univ ≤ 3/2 := by
  rw [activeSlopes,measureReal_def,Measure.map_apply chart_measurable MeasurableSet.univ,
    Set.preimage_univ]
  exact ⟨h.mass.1,h.mass.2.trans h.law.mass⟩

end BandGap

end Directions
