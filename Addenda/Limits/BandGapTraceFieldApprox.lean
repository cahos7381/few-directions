module

public import Addenda.Limits.BandGapTraceFieldTransfer

/-!
# A smooth approximation with bounds uniform in the source and the error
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


/-- Locally uniform limits of gradients of smooth subharmonic functions. -/
def positiveTraceField (h : ℂ → ℂ) : Prop :=
  Continuous h ∧ ∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ → ∃ v : ℂ → ℝ,
    ContDiff ℝ 2 v ∧ ∀ z ∈ Q R, 0 ≤ lap v z ∧ ‖traceField v z - h z‖ < δ

theorem positive_trace_field (hu : ContDiff ℝ 2 u) (hl : ∀ z, 0 ≤ lap u z) :
    positiveTraceField (traceField u) := by
  refine ⟨trace_field_cont hu,fun R _ δ hδ => ⟨u,hu,fun z _ => ⟨hl z,?_⟩⟩⟩
  rwa [sub_self,norm_zero]

theorem field_compact_source [IsFiniteMeasure μ] (hc : IsCompact E)
    (hl : uniformLight μ E) (ht : uniformTrace μ E f)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ z, ‖softGradient μ ε E z‖ ≤ M)
    (hL : 0 < L) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < L ∧ ∃ K : Set ℂ, IsCompact K ∧ E ⊆ K ∧
      (∀ z, ‖softGradient (μ.restrict K) ε E z‖ ≤ M+1) ∧
      ∀ p ∈ E, ∀ z ∈ Metric.ball p ε,
        ‖softGradient (μ.restrict K) ε E z - f p‖ < δ := by
  have hh := half_pos hδ
  obtain ⟨ε,he,ha⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Set.Ioo 0 L
    from Ioo_mem_nhdsGT hL).and (trace_gradient_ball hl ht hh)).exists
  obtain ⟨K,hk,hs,hq⟩ := soft_compact_approx μ hc he.1 (lt_min hh one_pos)
  have hw (z : ℂ) : ‖softGradient (μ.restrict K) ε E z - softGradient μ ε E z‖ <
      min (δ/2) 1 := by rw [norm_sub_rev]; exact hq z
  refine ⟨ε,he.1,he.2,K,hk,hs,fun z => ?_,fun p hp z hz => ?_⟩
  · have h := norm_le_norm_sub_add (softGradient (μ.restrict K) ε E z) (softGradient μ ε E z)
    exact h.trans ((add_le_add (lt_min_iff.mp (hw z)).2.le (hm ε he.1 z)).trans_eq (add_comm _ _))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (softGradient μ ε E z) _).trans_lt ?_
  exact (add_lt_add (lt_min_iff.mp (hw z)).1
    (ha p hp z (Metric.ball_subset_closedBall hz))).trans_eq (add_halves δ)

end BandGap

end Directions
