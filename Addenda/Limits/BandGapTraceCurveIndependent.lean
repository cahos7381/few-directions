module

public import Addenda.Limits.BandGapTraceCurveMain
public import Mathlib.Algebra.MvPolynomial.Cardinal

/-!
# Simultaneous algebraic independence over any fixed countable coefficient field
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


theorem countable_trace_polynomials (k : Type*) [Field k] [Countable k] :
    Countable (MvPolynomial (Fin 2) k) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  exact MvPolynomial.cardinalMk_le_max_lift.trans (by simp)

theorem trace_independent (μ : Measure ℂ) [IsFiniteMeasure μ]
    (k : Type*) [Field k] [Countable k] [Algebra k ℂ] :
    ∀ᵐ p ∂μ, ZeroLineDensity μ p → ∀ c : ℂ,
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c) → AlgebraicIndependent k ![p,c] := by
  let _ := countable_trace_polynomials k
  have hq : ∀ᵐ p ∂μ, ∀ A : MvPolynomial (Fin 2) k, ZeroLineDensity μ p → ∀ c : ℂ,
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c) →
      MvPolynomial.aeval ![p,c] A = 0 → A = 0 := by
    apply ae_all_iff.mpr
    intro A
    by_cases ha : A = 0
    · exact ae_of_all _ fun _ _ _ _ _ => ha
    have hb : MvPolynomial.map (algebraMap k ℂ) A ≠ 0 :=
      (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap k ℂ).injective)).mpr ha
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (polynomial_trace_null μ hb)]
      with p hp hd c ht he
    exact (hp ⟨hd,c,by rw [MvPolynomial.eval_map,← MvPolynomial.aeval_def]; exact he,ht⟩).elim
  filter_upwards [hq] with p hp hd c ht
  exact algebraicIndependent_iff.mpr (fun A => hp A hd c ht)

theorem diffuse_trace_independent (μ : Measure ℂ) [IsFiniteMeasure μ]
    (k : Type*) [Field k] [Countable k] [Algebra k ℂ] (hd : LengthDiffuse μ) :
    ∀ᵐ p ∂μ, ∀ c : ℂ, Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c) →
      AlgebraicIndependent k ![p,c] := by
  filter_upwards [density_zero_ae hd μ,trace_independent μ k] with _ h t using t h

theorem dependent_trace_carried (μ : Measure ℂ) [IsFiniteMeasure μ]
    (k : Type*) [Field k] [Countable k] [Algebra k ℂ] :
    LengthCarried (μ.restrict {p | ∃ c : ℂ, ¬ AlgebraicIndependent k ![p,c] ∧
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)}) := by
  apply carried_of_ambient_positive
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [trace_independent μ k] with p hp
  rintro ⟨⟨c,hc,ht⟩,hd⟩
  exact hc (hp hd c ht)

end BandGap

end Directions
