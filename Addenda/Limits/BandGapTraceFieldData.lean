module

public import Addenda.Limits.BandGapTraceFreeLaw

/-!
# The complex gradient and the Laplacian under addition of an external field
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

variable {b g : ℂ → ℝ} {B : ℝ}

variable {C H : ℝ}

variable {u v : ℂ → ℝ} {D L : ℝ} {h : ℂ → ℂ}


/-- Complex gradient convention consistent with the kernel 1/(z-w). -/
def traceField (u : ℂ → ℝ) (z : ℂ) : ℂ := (dx u z : ℂ) - I * (dy u z : ℂ)

theorem trace_field_cont (hu : ContDiff ℝ 2 u) : Continuous (traceField u) := by
  have hx : Continuous (dx u) := (partial_c1 hu 1).continuous
  have hy : Continuous (dy u) := (partial_c1 hu I).continuous
  exact hx.ofReal.sub (continuous_const.mul hy.ofReal)

theorem trace_field_max (u : ℂ → ℝ) (z : ℂ) :
    max |dx u z| |dy u z| ≤ ‖traceField u z‖ := by
  have hx := Complex.abs_re_le_norm (traceField u z)
  have hy := Complex.abs_im_le_norm (traceField u z)
  simp only [traceField,Complex.sub_re,Complex.sub_im,Complex.I_mul_re,Complex.I_mul_im,
    Complex.ofReal_re,Complex.ofReal_im,neg_zero,sub_zero,zero_sub,abs_neg] at hx hy
  exact max_le hx hy

theorem trace_field_add_dx (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    dx (fun z => u z + v z) = fun z => dx u z + dx v z := by
  funext z
  rw [dx,fderiv_fun_add (hu z) (hv z)]
  rfl

theorem trace_field_add_dy (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    dy (fun z => u z + v z) = fun z => dy u z + dy v z := by
  funext z
  rw [dy,fderiv_fun_add (hu z) (hv z)]
  rfl

theorem trace_field_add (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (z : ℂ) :
    traceField (fun z => u z + v z) z = traceField u z + traceField v z := by
  have ha := hu.differentiable (by decide)
  have hb := hv.differentiable (by decide)
  unfold traceField
  rw [trace_field_add_dx ha hb,trace_field_add_dy ha hb,Complex.ofReal_add,Complex.ofReal_add]
  ring

theorem trace_lap_add (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (z : ℂ) :
    lap (fun z => u z + v z) z = lap u z + lap v z := by
  have ha := hu.differentiable (by decide)
  have hb := hv.differentiable (by decide)
  have hd {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) : Differentiable ℝ (dx f) :=
    (partial_c1 hf 1).differentiable one_ne_zero
  have he {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) : Differentiable ℝ (dy f) :=
    (partial_c1 hf I).differentiable one_ne_zero
  unfold lap
  rw [trace_field_add_dx ha hb,trace_field_add_dy ha hb,
    trace_field_add_dx (hd hu) (hd hv),trace_field_add_dy (he hu) (he hv)]
  ring

end BandGap

end Directions
