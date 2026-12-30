module

public import Addenda.Limits.BandGapTraceCurveIndependent

/-!
# A vertical analytic inverse with a varying target parameter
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

variable {φ : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}


/-- The vertical inverse depends holomorphically on the source and on the target. -/
theorem trace_vertical_inverse (hf : AnalyticAt ℂ F q) (hv : traceVertical F q ≠ 0) :
    ∃ φ : ℂ × ℂ → ℂ, AnalyticAt ℂ φ (q.1,F q) ∧
      ∀ᶠ v in 𝓝 q, φ (v.1,F v) = v.2 := by
  let B := fun u : (ℂ × ℂ) × ℂ => F (u.1.1,u.2) - u.1.2
  let a := (q.1,F q)
  let p := (a,q.2)
  have ha : AnalyticAt ℂ B p := by
    have h₁ : AnalyticAt ℂ (fun u : (ℂ × ℂ) × ℂ => (u.1.1,u.2)) p :=
      (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
    have h₂ : AnalyticAt ℂ (fun u : (ℂ × ℂ) × ℂ => u.1.2) p :=
      analyticAt_snd.comp analyticAt_fst
    exact (hf.comp (f := fun u : (ℂ × ℂ) × ℂ => (u.1.1,u.2)) (x := p) h₁).sub h₂
  have hu : HasDerivAt (fun v : ℂ => (a,v)) (0,1) q.2 := by
    simpa using ((hasFDerivAt_const (𝕜 := ℂ) a q.2).prodMk (hasFDerivAt_id q.2)).hasDerivAt
  have hI : (fderiv ℂ B p ∘L ContinuousLinearMap.inr ℂ (ℂ × ℂ) ℂ).IsInvertible := by
    apply trace_scalar_invertible
    change fderiv ℂ B p (0,1) ≠ 0
    rw [← (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt q.2 hu).deriv]
    change deriv (fun w => F (q.1,w) - F q) q.2 ≠ 0
    rw [deriv_sub_const,trace_vertical_deriv hf]
    exact hv
  have hc : ContDiffAt ℂ ω B p := ha.contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  refine ⟨hc.implicitFunction hn hI,(hc.contDiffAt_implicitFunction hn hI).analyticAt,?_⟩
  have he : ContinuousAt (fun v : ℂ × ℂ => ((v.1,F v),v.2)) q :=
    (continuousAt_fst.prodMk hf.continuousAt).prodMk continuousAt_snd
  filter_upwards [he.eventually (hc.eventually_apply_eq_iff_implicitFunction hn hI)] with z hz
  exact hz.mp (show F z - F z = F q - F q by simp)

end BandGap

end Directions
