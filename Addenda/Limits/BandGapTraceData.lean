module

public import Directions.Rigidity.TideCarried

/-!
# Discrete truncations, measurable trace sets and all-scale principal values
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


/-- Uniform principal values on E with a possibly nonconstant prescribed trace. -/
def uniformTrace (μ : Measure ℂ) (E : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 < R ∧ ∀ p ∈ E,
    ∀ r : ℝ, 0 < r → r ≤ R → ‖truncatedCauchy μ p r - f p‖ < δ

def sampledCauchy (μ : Measure ℂ) (n : ℕ) (p : ℂ) : ℂ :=
  truncatedCauchy μ p (tick n)

def traceSites (μ : Measure ℂ) (f : ℂ → ℂ) :=
  thin μ ∩ {p | Tendsto (fun n => sampledCauchy μ n p) atTop (𝓝 (f p))}

theorem sampled_measurable (μ : Measure ℂ) [IsFiniteMeasure μ] (n : ℕ) :
    Measurable (sampledCauchy μ n) := by
  have he : Measurable (fun v : ℂ × ℂ => cutCauchy v.1 (tick n) v.2) := by
    unfold cutCauchy
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop))
      (by fun_prop) measurable_const
  exact (he.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

theorem trace_measurable (μ : Measure ℂ) [IsFiniteMeasure μ] (hf : Measurable f) :
    MeasurableSet (traceSites μ f) := by
  apply (thin_measurable μ).inter
  have he (p : ℂ) : Tendsto (fun n => sampledCauchy μ n p) atTop (𝓝 (f p)) ↔
      Tendsto (fun n => sampledCauchy μ n p - f p) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.trans tendsto_zero_iff_norm_tendsto_zero.symm
  simp only [he]
  exact measurableSet_tendsto _ (fun n => (sampled_measurable μ n).sub hf)

theorem mem_trace (hd : ZeroLineDensity μ p)
    (ht : Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 (f p))) : p ∈ traceSites μ f := by
  exact ⟨mem_thin hd,ht.comp tick_tends⟩

end BandGap

end Directions
