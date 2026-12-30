module

public import Addenda.Limits.BandGapTraceCurveIndependent

/-!
# Analytic relations for principal values and algebraic independence at zero-density points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

open BandGap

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

theorem jamison_band_trace_curve_proper_null (μ : Measure ℂ) [IsFiniteMeasure μ] (F : ℂ × ℂ → ℂ) :
    μ (graphSites μ (properTraceCurve F)) = 0 :=
  proper_curve_null μ F

theorem jamison_band_trace_curve_proper_carried (μ : Measure ℂ) [IsFiniteMeasure μ] (F : ℂ × ℂ → ℂ) :
    LengthCarried (μ.restrict {p | ∃ c : ℂ, (p,c) ∈ properTraceCurve F ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)}) :=
  proper_curve_carried μ F

theorem jamison_band_trace_curve_analytic_null (μ : Measure ℂ) [IsFiniteMeasure μ] {U : Set (ℂ × ℂ)}
    (hf : AnalyticOnNhd ℂ F U) (hu : IsPreconnected U) (hn : ∃ q ∈ U, F q ≠ 0) :
    μ {p | ZeroLineDensity μ p ∧ ∃ c : ℂ, (p,c) ∈ U ∧ F (p,c) = 0 ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} = 0 :=
  analytic_curve_null μ hf hu hn

theorem jamison_band_trace_curve_analytic_carried (μ : Measure ℂ) [IsFiniteMeasure μ] {U : Set (ℂ × ℂ)}
    (hf : AnalyticOnNhd ℂ F U) (hu : IsPreconnected U) (hn : ∃ q ∈ U, F q ≠ 0) :
    LengthCarried (μ.restrict {p | ∃ c : ℂ, (p,c) ∈ U ∧ F (p,c) = 0 ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)}) :=
  analytic_curve_carried μ hf hu hn

theorem jamison_band_trace_curve_entire_null (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hf : AnalyticOnNhd ℂ F Set.univ) (hn : ∃ q, F q ≠ 0) :
    μ {p | ZeroLineDensity μ p ∧ ∃ c : ℂ, F (p,c) = 0 ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} = 0 :=
  entire_curve_null μ hf hn

theorem jamison_band_trace_curve_entire_carried (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hf : AnalyticOnNhd ℂ F Set.univ) (hn : ∃ q, F q ≠ 0) :
    LengthCarried (μ.restrict {p | ∃ c : ℂ, F (p,c) = 0 ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)}) :=
  entire_curve_carried μ hf hn

theorem jamison_band_trace_curve_polynomial_null (μ : Measure ℂ) [IsFiniteMeasure μ]
    {A : MvPolynomial (Fin 2) ℂ} (ha : A ≠ 0) :
    μ {p | ZeroLineDensity μ p ∧ ∃ c : ℂ, MvPolynomial.eval ![p,c] A = 0 ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} = 0 :=
  polynomial_trace_null μ ha

theorem jamison_band_trace_curve_polynomial_carried (μ : Measure ℂ) [IsFiniteMeasure μ]
    {A : MvPolynomial (Fin 2) ℂ} (ha : A ≠ 0) :
    LengthCarried (μ.restrict {p | ∃ c : ℂ, MvPolynomial.eval ![p,c] A = 0 ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)}) :=
  polynomial_trace_carried μ ha

theorem jamison_band_trace_curve_polynomial_upper (μ : Measure ℂ) [IsFiniteMeasure μ]
    {A : MvPolynomial (Fin 2) ℂ} (ha : A ≠ 0) :
    ∀ᵐ p ∂μ, ∀ c : ℂ, MvPolynomial.eval ![p,c] A = 0 →
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c) → 0 < upperLinearDensity μ p :=
  polynomial_trace_upper μ ha

theorem jamison_band_trace_curve_independent (μ : Measure ℂ) [IsFiniteMeasure μ]
    (k : Type*) [Field k] [Countable k] [Algebra k ℂ] :
    ∀ᵐ p ∂μ, ZeroLineDensity μ p → ∀ c : ℂ,
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c) → AlgebraicIndependent k ![p,c] :=
  trace_independent μ k

theorem jamison_band_trace_curve_diffuse (μ : Measure ℂ) [IsFiniteMeasure μ]
    (k : Type*) [Field k] [Countable k] [Algebra k ℂ] (hd : LengthDiffuse μ) :
    ∀ᵐ p ∂μ, ∀ c : ℂ, Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c) →
      AlgebraicIndependent k ![p,c] :=
  diffuse_trace_independent μ k hd

theorem jamison_band_trace_curve_dependent_carried (μ : Measure ℂ) [IsFiniteMeasure μ]
    (k : Type*) [Field k] [Countable k] [Algebra k ℂ] :
    LengthCarried (μ.restrict {p | ∃ c : ℂ, ¬ AlgebraicIndependent k ![p,c] ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)}) :=
  dependent_trace_carried μ k

end Directions
