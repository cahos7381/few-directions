module

public import Addenda.Limits.BandGapTraceBound

/-!
# Subtracting the real part of cz translates the complex gradient by minus c
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric Wolff
open scoped Topology ENNReal

variable {μ : Measure ℂ} {p z w x y c : ℂ} {r t d R M A δ ε : ℝ}
    {K E S T : Set ℂ} {f : ℂ → ℂ}


variable {u : ℂ → ℝ}

def traceLinear (c : ℂ) : ℂ →L[ℝ] ℝ := c.re • Complex.reCLM - c.im • Complex.imCLM

theorem trace_linear_apply (c z : ℂ) : traceLinear c z = (c*z).re := by
  simp [traceLinear,Complex.mul_re,smul_eq_mul]

def traceTilt (u : ℂ → ℝ) (c : ℂ) : ℂ → ℝ := fun z => u z - traceLinear c z

theorem trace_tilt_smooth (hu : ContDiff ℝ 2 u) (c : ℂ) :
    ContDiff ℝ 2 (traceTilt u c) := by
  exact hu.sub (traceLinear c).contDiff

theorem trace_tilt_dx (hu : ContDiff ℝ 2 u) (c : ℂ) :
    dx (traceTilt u c) = fun z => dx u z - traceLinear c 1 := by
  funext z
  unfold traceTilt
  rw [dx,fderiv_fun_sub (hu.differentiable (by decide) z)
    (traceLinear c).differentiableAt,ContinuousLinearMap.fderiv]
  rfl

theorem trace_tilt_dy (hu : ContDiff ℝ 2 u) (c : ℂ) :
    dy (traceTilt u c) = fun z => dy u z - traceLinear c I := by
  funext z
  unfold traceTilt
  rw [dy,fderiv_fun_sub (hu.differentiable (by decide) z)
    (traceLinear c).differentiableAt,ContinuousLinearMap.fderiv]
  rfl

theorem trace_tilt_lap (hu : ContDiff ℝ 2 u) (c : ℂ) :
    lap (traceTilt u c) = lap u := by
  funext z
  rw [lap,trace_tilt_dx hu,trace_tilt_dy hu,dx,dy,fderiv_sub_const,fderiv_sub_const]
  rfl

theorem trace_tilt_grad (hu : ContDiff ℝ 2 u) (c z : ℂ) :
    (dx (traceTilt u c) z : ℂ) - I * (dy (traceTilt u c) z : ℂ) =
    (dx u z : ℂ) - I * (dy u z : ℂ) - c := by
  rw [trace_tilt_dx hu,trace_tilt_dy hu,trace_linear_apply,trace_linear_apply,
    mul_one,Complex.mul_I_re]
  apply Complex.ext <;> simp
  ring

end BandGap

end Directions
