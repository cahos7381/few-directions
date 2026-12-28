module

public import Directions.Reduction.Trace27EdgeCoordinates

/-!
# The weighted product of ordinary layers on separated rectangles
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace CutKernel

open Filter Chord
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {Λ : Measure ℝ} {X Y G : Set ℝ} {R : ℝ}
    {F : ℝ × ℝ → ENNReal} {Φ : Pair → ENNReal}

def jacobian (w : Pair) := ENNReal.ofReal (len w.2)

theorem jacobian_meas : Measurable jacobian := by unfold jacobian len; fun_prop

def sliceLaw (ρ : Measure (ℝ × ℝ)) (R : ℝ) (G : Set ℝ) :=
  (joinLaw (parameterArea.restrict (admissible G))
    (fun z => (field ρ R z).prod (field ρ R z))).withDensity jacobian

theorem slice_integral [IsFiniteMeasure ρ] (R : ℝ) (G : Set ℝ) (hf : Measurable Φ) :
    (∫⁻ w, Φ w ∂sliceLaw ρ R G) =
      ∫⁻ z in admissible G, ∫⁻ x, Φ (z,x) * ENNReal.ofReal (len x)
        ∂(field ρ R z).prod (field ρ R z) ∂parameterArea := by
  rw [sliceLaw,lintegral_withDensity_eq_lintegral_mul _ jacobian_meas hf,mul_comm,
    joinLaw_integral (measurable_square (field_meas ρ R)) (hf.mul jacobian_meas)]
  rfl

theorem slice_area [IsFiniteMeasure ρ] (R : ℝ) (G : Set ℝ)
    (hx : MeasurableSet X) (hy : MeasurableSet Y) (hf : Measurable F) :
    readAxes (sliceLaw ρ R G) X Y F =
      ∫⁻ z in admissible G, boxMoment (field ρ R z) X Y * F z ∂parameterArea := by
  let A := (Prod.snd : Pair → ℝ × ℝ) ⁻¹' (X ×ˢ Y)
  have ha : MeasurableSet A := measurable_snd (hx.prod hy)
  have ht : Measurable (A.indicator (fun w => F w.1)) :=
    (hf.comp measurable_fst).indicator ha
  rw [readAxes,← lintegral_indicator ha,slice_integral R G ht]
  apply lintegral_congr
  intro z
  have hm : Measurable (fun x => ENNReal.ofReal (len x)) := by unfold len; fun_prop
  rw [boxMoment_eq,← lintegral_mul_const _ hm,← lintegral_indicator (hx.prod hy)]
  apply lintegral_congr
  intro x
  by_cases h : x ∈ X ×ˢ Y
  · rw [indicator_of_mem (show (z,x) ∈ A from h), indicator_of_mem h,mul_comm]
  · rw [indicator_of_notMem (show (z,x) ∉ A from h), indicator_of_notMem h,zero_mul]

theorem separated_rect [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] (hr : 0 ≤ R)
    (hp : HorizontalBound ρ R) (ho : ObservationBound ρ Λ)
    (hg : Apart X Y) (hx : MeasurableSet X) (hy : Horizon Y)
    (hm : MeasurableSet G) (ha : Λ.restrict G ≪ volume)
    {W : Set (ℝ × ℝ)} (hw : MeasurableSet W) :
    physicalLaw ρ G (W ×ˢ (X ×ˢ Y)) = sliceLaw ρ R G (W ×ˢ (X ×ˢ Y)) := by
  have hf : Measurable (W.indicator (fun _ => (1:ENNReal))) := measurable_const.indicator hw
  rw [← readAxes_indicator _ _ _ hw,← readAxes_indicator _ _ _ hw,
    physical_area hr hp ho hg hx hy hm ha hf, slice_area R G hx hy.meas hf]

end CutKernel

end Trace
end Directions
