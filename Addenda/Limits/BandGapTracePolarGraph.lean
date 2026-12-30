module

public import Addenda.Limits.BandGapTracePolarEnergy

/-!
# Measurable local graph windows and continuity on the selected source set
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


def polarGraph (μ : Measure ℂ) (a : ℂ) (ρ : ℝ) (z : ℂ) : ℂ × ℂ :=
  (a+ρ*z,traceValue μ z)

theorem polar_graph_measurable (μ : Measure ℂ) [IsFiniteMeasure μ] (a : ℂ) (ρ : ℝ) :
    Measurable (polarGraph μ a ρ) := by
  exact (show Measurable (fun z : ℂ => a + ρ*z) by fun_prop).prodMk (trace_value_measurable μ)

def polarWindow (μ : Measure ℂ) (a : ℂ) (ρ : ℝ) (F : ℂ × ℂ → ℂ)
    (U : Set (ℂ × ℂ)) (T : Set ℂ) :=
  {z | z ∈ Metric.ball (0:ℂ) 1 ∧ z ∈ traceSites μ (traceValue μ) ∧
    polarGraph μ a ρ z ∈ U ∧ F (polarGraph μ a ρ z) ∈ T}

theorem polar_window_measurable (μ : Measure ℂ) [IsFiniteMeasure μ] (a : ℂ) (ρ : ℝ)
    (ho : IsOpen U) (hf : ContinuousOn F U) (hs : MeasurableSet T) :
    MeasurableSet (polarWindow μ a ρ F U T) := by
  have he := polar_graph_measurable μ a ρ
  let g := U.piecewise F (fun _ => 0)
  have hg : Measurable g := hf.measurable_piecewise continuousOn_const ho.measurableSet
  have hq : polarWindow μ a ρ F U T = Metric.ball 0 1 ∩
      (traceSites μ (traceValue μ) ∩
      (polarGraph μ a ρ ⁻¹' U ∩ (g ∘ polarGraph μ a ρ) ⁻¹' T)) := by
    ext p
    simp only [polarWindow,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_preimage,Function.comp_apply]
    by_cases h : polarGraph μ a ρ p ∈ U <;> simp [h,g]
  rw [hq]
  exact measurableSet_ball.inter ((trace_measurable μ (trace_value_measurable μ)).inter
    ((he ho.measurableSet).inter ((hg.comp he) hs)))

theorem polar_graph_continuous (μ : Measure ℂ) [IsFiniteMeasure μ] (a : ℂ) (ρ : ℝ)
    (hc : IsCompact E) (hl : uniformLight μ E) (ht : uniformTrace μ E (traceValue μ)) :
    ContinuousOn (polarGraph μ a ρ) E := by
  exact (show ContinuousOn (fun z : ℂ => a + ρ*z) E by fun_prop).prodMk
    (trace_continuous_free hc hl ht)

end BandGap

end Directions
