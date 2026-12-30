module

public import Addenda.Limits.BandGapTraceLocalCarried
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Analytic.Order

/-!
# Vertical jets of analytic equations and the scalar inverse criterion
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

variable {a : ℂ} {ρ : ℝ}

variable {F : ℂ × ℂ → ℂ} {q : ℂ × ℂ} {n : ℕ}
open scoped ContDiff


/-- Repeated differentiation in the second complex argument only. -/
def traceVertical (F : ℂ × ℂ → ℂ) : ℂ × ℂ → ℂ :=
  fun q => fderiv ℂ F q (0,1)

def traceVerticalJet (F : ℂ × ℂ → ℂ) : ℕ → ℂ × ℂ → ℂ
  | 0 => F
  | n+1 => traceVertical (traceVerticalJet F n)

theorem trace_vertical_analytic (hf : AnalyticAt ℂ F q) :
    AnalyticAt ℂ (traceVertical F) q := by
  exact ((hf.fderiv.contDiffAt (n := ω)).clm_apply contDiffAt_const).analyticAt

theorem trace_jet_analytic (hf : AnalyticAt ℂ F q) (n : ℕ) :
    AnalyticAt ℂ (traceVerticalJet F n) q := by
  induction n with
  | zero => exact hf
  | succ n ih => exact trace_vertical_analytic ih

theorem trace_vertical_deriv (hf : AnalyticAt ℂ F (p,w)) :
    deriv (fun v => F (p,v)) w = traceVertical F (p,w) := by
  have hu : HasDerivAt (fun v : ℂ => (p,v)) (0,1) w := by
    simpa using ((hasFDerivAt_const (𝕜 := ℂ) p w).prodMk (hasFDerivAt_id w)).hasDerivAt
  exact (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt w hu).deriv

theorem trace_jet_eq (hf : ∀ w, AnalyticAt ℂ F (p,w)) (n : ℕ) :
    iteratedDeriv n (fun v => F (p,v)) = fun v => traceVerticalJet F n (p,v) := by
  induction n with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext w
    exact trace_vertical_deriv (trace_jet_analytic (hf w) n)

theorem trace_scalar_invertible (L : ℂ →L[ℂ] ℂ) (h : L 1 ≠ 0) : L.IsInvertible := by
  have he : (L : ℂ → ℂ) = Homeomorph.mulRight₀ (L 1) h := by
    funext z
    change L z = z * L 1
    simpa using L.map_smul z (1:ℂ)
  rw [ContinuousLinearMap.isInvertible_iff_isHomeomorph,he]
  exact (Homeomorph.mulRight₀ (L 1) h).isHomeomorph

end BandGap

end Directions
