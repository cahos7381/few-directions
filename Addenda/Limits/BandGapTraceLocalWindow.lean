module

public import Addenda.Limits.BandGapTraceLocalEnergy

/-!
# Polar targets are avoided on a unit disk with an analytic correction on the observation square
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


def fieldSites (μ : Measure ℂ) (h : ℂ → ℂ) (T : Set ℂ) :=
  {p | ZeroLineDensity μ p ∧ ∃ c : ℂ, c + h p ∈ T ∧
    Tendsto (truncatedCauchy μ p) (𝓝[>] 0) (𝓝 c)}

theorem square_field_null (μ : Measure ℂ) [IsFiniteMeasure μ] (hh : squareApprox h)
    (hg : Measurable h) (hs : MeasurableSet T) (hp : logPolar T) :
    μ (Metric.ball 0 1 ∩ fieldSites μ h T) = 0 := by
  have hf := trace_value_measurable μ
  have hw : Metric.ball 0 1 ∩ fieldSites μ h T ⊆ traceSites μ (traceValue μ) := by
    rintro p ⟨_,hd,c,_,ht⟩
    exact trace_value_mem hd ht
  by_contra hn
  obtain ⟨E,he,hc,hm,hl,hu⟩ := trace_piece hf
    (measurableSet_ball.inter (field_target_measurable μ hg hs)) hw (pos_iff_ne_zero.mpr hn)
  have hb (p : ℂ) (h : p ∈ E) : ‖p‖ ≤ 1 := by
    simpa only [dist_zero_right] using (Metric.mem_ball.mp (he h).1).le
  obtain ⟨_,hq⟩ := square_field_nonpolar hc hm hb hf hl hu hh hg
  have ha : (fun p => traceValue μ p + h p) '' E ⊆ T := by
    rintro _ ⟨p,hw,rfl⟩
    obtain ⟨_,c,hc,ht⟩ := (he hw).2
    change traceValue μ p + h p ∈ T
    rwa [trace_value_eq ht]
  exact hq (fun K hk => hp K (hk.trans ha))

theorem square_field_trim (hh : squareApprox h) :
    ∃ g : ℂ → ℂ, Measurable g ∧ squareApprox g ∧ ∀ p ∈ Q 4, g p = h p := by
  let g := (Q 4).piecewise h (fun _ => 0)
  have hg : Measurable g := (square_approx_cont hh).measurable_piecewise
    continuousOn_const (entropy_Q_compact 4).measurableSet
  have hs (p : ℂ) (hp : p ∈ Q 4) : g p = h p := Set.piecewise_eq_of_mem _ _ _ hp
  refine ⟨g,hg,?_,hs⟩
  intro δ hδ
  obtain ⟨f,hf,ht⟩ := hh δ hδ
  exact ⟨f,hf,fun z hz => by rw [hs z hz]; exact ht z hz⟩

end BandGap

end Directions
