module

public import Addenda.Limits.BandGapTraceCurvePolynomial
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Algebraic principal values force positive upper linear density and finite-length carriers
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


theorem trace_polynomial_nonzero {A : MvPolynomial (Fin 2) ℂ} (ha : A ≠ 0) :
    ∃ q : ℂ × ℂ, MvPolynomial.eval ![q.1,q.2] A ≠ 0 := by
  by_contra! h
  apply ha
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  simpa only [trace_pair_eq] using h (x 0,x 1)

theorem polynomial_trace_null (μ : Measure ℂ) [IsFiniteMeasure μ]
    {A : MvPolynomial (Fin 2) ℂ} (ha : A ≠ 0) :
    μ {p | ZeroLineDensity μ p ∧ ∃ c : ℂ, MvPolynomial.eval ![p,c] A = 0 ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} = 0 := by
  exact entire_curve_null μ (trace_polynomial_analytic A) (trace_polynomial_nonzero ha)

theorem polynomial_trace_carried (μ : Measure ℂ) [IsFiniteMeasure μ]
    {A : MvPolynomial (Fin 2) ℂ} (ha : A ≠ 0) :
    LengthCarried (μ.restrict {p | ∃ c : ℂ, MvPolynomial.eval ![p,c] A = 0 ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)}) := by
  exact entire_curve_carried μ (trace_polynomial_analytic A) (trace_polynomial_nonzero ha)

theorem polynomial_trace_upper (μ : Measure ℂ) [IsFiniteMeasure μ]
    {A : MvPolynomial (Fin 2) ℂ} (ha : A ≠ 0) :
    ∀ᵐ p ∂μ, ∀ c : ℂ, MvPolynomial.eval ![p,c] A = 0 →
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c) → 0 < upperLinearDensity μ p := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (polynomial_trace_null μ ha)] with p hp c hc ht
  exact upper_density_pos_iff.mpr fun h => hp ⟨h,c,hc,ht⟩

end BandGap

end Directions
