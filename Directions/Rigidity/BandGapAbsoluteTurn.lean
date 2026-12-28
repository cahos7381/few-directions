module

public import Directions.Rigidity.BandGapAbsoluteControl
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# One complete turn parametrizes the direction circle by arc length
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


open scoped Real


/-- Arc length on the direction code circle via one positive turn. -/
def arcLength : Measure ℂ :=
  (volume.restrict (Set.Ioc 0 (2*π))).map (circleMap 0 1)

theorem turn_measurable : Measurable (circleMap 0 1) := by
  unfold circleMap
  fun_prop

instance arcLength_finite : IsFiniteMeasure arcLength := by
  unfold arcLength
  infer_instance

theorem arcLength_total : arcLength Set.univ = ENNReal.ofReal (2*π) := by
  rw [arcLength,Measure.map_apply turn_measurable MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]

theorem wrap_turn (x : ℝ) :
    ∃ θ ∈ Set.Ioc 0 (2*π), circleMap 0 1 θ = wrap x := by
  have h := circleMap_zero_norm_arg (wrap x)
  rw [wrap_norm] at h
  by_cases hp : 0 < (wrap x).arg
  · exact ⟨(wrap x).arg,⟨hp,by linarith [arg_le_pi (wrap x),Real.pi_pos]⟩,h⟩
  exact ⟨(wrap x).arg+2*π,
    ⟨by linarith [neg_pi_lt_arg (wrap x),Real.pi_pos],by linarith⟩,
    (periodic_circleMap _ _ _).trans h⟩

theorem turn_chart (x θ : ℝ) (he : circleMap 0 1 θ = wrap x) :
    1 + Real.cos θ ≠ 0 ∧ Real.sin θ / (1+Real.cos θ) = x := by
  have hx : chart (wrap x) = x := by
    rw [wrap, chart_slope (by simp),axis_im,axis_re,div_one]
  rw [← he, chart, circleMap_zero_re, circleMap_zero_im, one_mul, one_mul] at hx
  refine ⟨fun h => ?_,hx⟩
  rw [h,div_zero] at hx
  rw [← hx] at he
  have ha := congrArg Complex.re he
  rw [circleMap_zero_re,one_mul] at ha
  have hb : wrap 0 = 1 := by simp [wrap,Directions.axis,code]
  rw [hb,one_re] at ha
  linarith

end BandGap

end Directions
