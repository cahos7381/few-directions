module

public import Addenda.Limits.BandGapTraceFieldMain
public import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Every entire function is the complex gradient of a harmonic primitive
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


theorem holomorphic_dx_re (hf : HasDerivAt f c z) :
    dx (fun w => (f w).re) z = c.re := by
  have he := Complex.reCLM.hasFDerivAt.comp z (hf.hasFDerivAt.restrictScalars ℝ)
  change fderiv ℝ (Complex.reCLM ∘ f) z 1 = c.re
  rw [he.fderiv]
  change ((1:ℂ) * c).re = c.re
  rw [one_mul]

theorem holomorphic_dy_re (hf : HasDerivAt f c z) :
    dy (fun w => (f w).re) z = -c.im := by
  have he := Complex.reCLM.hasFDerivAt.comp z (hf.hasFDerivAt.restrictScalars ℝ)
  change fderiv ℝ (Complex.reCLM ∘ f) z I = -c.im
  rw [he.fderiv]
  exact Complex.I_mul_re c

theorem holomorphic_dy_im (hf : HasDerivAt f c z) :
    dy (fun w => (f w).im) z = c.re := by
  have he := Complex.imCLM.hasFDerivAt.comp z (hf.hasFDerivAt.restrictScalars ℝ)
  change fderiv ℝ (Complex.imCLM ∘ f) z I = c.re
  rw [he.fderiv]
  exact Complex.I_mul_im c

theorem holomorphic_positive_field (hh : Differentiable ℂ h) : positiveTraceField h := by
  obtain ⟨F,hF⟩ := hh.isExactOn_univ
  have hd (z : ℂ) : HasDerivAt F (h z) z := hF z (Set.mem_univ _)
  have hf : Differentiable ℂ F := fun z => (hd z).differentiableAt
  let u := fun z => (F z).re
  have hu : ContDiff ℝ 2 u :=
    Complex.reCLM.contDiff.comp (hf.contDiff.restrict_scalars ℝ)
  have hx : dx u = fun z => (h z).re := funext fun z => holomorphic_dx_re (hd z)
  have hy : dy u = fun z => -(h z).im := funext fun z => holomorphic_dy_re (hd z)
  have he : traceField u = h := by
    funext z
    rw [traceField,hx,hy]
    apply Complex.ext <;> simp
  refine he ▸ positive_trace_field hu (fun z => ?_)
  have hq := (hh z).hasDerivAt
  rw [lap,hx,hy,holomorphic_dx_re hq,dy,fderiv_fun_neg]
  change 0 ≤ (deriv h z).re + -dy (fun w => (h w).im) z
  rw [holomorphic_dy_im hq,add_neg_cancel]

end BandGap

end Directions
