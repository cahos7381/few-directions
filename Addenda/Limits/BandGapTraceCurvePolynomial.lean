module

public import Addenda.Limits.BandGapTraceCurveConnected
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Bivariate polynomial evaluation in the source and the principal value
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


theorem trace_polynomial_analytic (A : MvPolynomial (Fin 2) ℂ) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ => MvPolynomial.eval ![q.1,q.2] A) Set.univ := by
  intro q _
  induction A using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact analyticAt_const
  | add A B ha hb =>
    simp only [map_add]
    exact ha.add hb
  | mul_X A i ha =>
    simp only [map_mul,MvPolynomial.eval_X]
    apply ha.mul
    fin_cases i
    · exact analyticAt_fst
    exact analyticAt_snd

theorem trace_pair_eq (x : Fin 2 → ℂ) : ![x 0,x 1] = x := by
  funext i
  fin_cases i <;> rfl

end BandGap

end Directions
