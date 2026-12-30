module

public import Addenda.Limits.BandGapTraceLogPolar

/-!
# A Borel version of the principal value and the null inverse image theorem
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


/-- The limit of discrete truncations on its convergence set. Values on
the complement never enter the statements about principal values. -/
def traceValue (μ : Measure ℂ) (p : ℂ) :=
  limUnder atTop (fun n => sampledCauchy μ n p)

theorem trace_value_measurable (μ : Measure ℂ) [IsFiniteMeasure μ] :
    Measurable (traceValue μ) := by
  exact (StronglyMeasurable.limUnder (l := atTop) (f := sampledCauchy μ)
    (fun n => (sampled_measurable μ n).stronglyMeasurable)).measurable

theorem trace_value_eq
    (h : Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)) : traceValue μ p = c := by
  exact (h.comp tick_tends).limUnder_eq

theorem trace_value_mem (hd : ZeroLineDensity μ p)
    (ht : Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)) :
    p ∈ traceSites μ (traceValue μ) := by
  apply mem_trace hd
  rw [trace_value_eq ht]
  exact ht

theorem principal_polar_preimage [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hs : MeasurableSet S) (hp : logPolar S) :
    μ {p | ZeroLineDensity μ p ∧ ∃ c ∈ S,
      Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)} = 0 := by
  refine measure_mono_null ?_ (principal_polar_null hk hμ (trace_value_measurable μ) hs hp)
  rintro p ⟨hd,c,hc,ht⟩
  refine ⟨hd,?_,?_⟩
  · rwa [trace_value_eq ht]
  rwa [trace_value_eq ht]

end BandGap

end Directions
