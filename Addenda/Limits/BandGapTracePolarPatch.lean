module

public import Addenda.Limits.BandGapTracePolarChart

/-!
# Uniform analytic correction over all target values attained in a graph neighbourhood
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


theorem vertical_patch (hf : AnalyticAt ℂ F q) (hv : traceVertical F q ≠ 0) :
    ∃ (ρ L H : ℝ) (V : Set (ℂ × ℂ)), 0 < ρ ∧ 1 ≤ L ∧ 0 ≤ H ∧
      V ∈ 𝓝 q ∧ IsOpen V ∧ ContinuousOn F V ∧
      (∀ v ∈ V, v.1 ∈ Metric.ball q.1 ρ) ∧
      ∀ c ∈ F '' V, ∃ g : ℂ → ℂ,
        squareApprox g ∧ (∀ z ∈ Q 4, ‖g z‖ ≤ H) ∧
        ∀ v ∈ V, ‖v.2 + g (traceZoom q.1 ρ v.1)‖ ≤ L * ‖F v - c‖ := by
  obtain ⟨φ,hφ,he⟩ := trace_vertical_inverse hf hv
  obtain ⟨L,W,hW,hl⟩ := hφ.hasStrictFDerivAt.exists_lipschitzOnWith
  let H := ‖φ (q.1,F q)‖ + 1
  have hH : 0 ≤ H := by unfold H; positivity
  have hh : ∀ᶠ u in 𝓝 (q.1,F q), ‖φ u‖ ≤ H :=
    (hφ.continuousAt.norm.eventually (ge_mem_nhds (by unfold H; linarith)))
  obtain ⟨r,hr,hu⟩ := Metric.nhds_basis_ball.eventually_iff.mp
    ((hφ.eventually_analyticAt.and hh).and (show ∀ᶠ u in 𝓝 (q.1,F q), u ∈ W from hW))
  let ρ := r/11
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hr' : 11 * ρ = r := by unfold ρ; ring
  have ha (u : ℂ × ℂ) (h : u ∈ Metric.ball (q.1,F q) (11*ρ)) :
      AnalyticAt ℂ φ u ∧ ‖φ u‖ ≤ H := (hu (hr' ▸ h : u ∈ Metric.ball (q.1,F q) r)).1
  have h₁ : ∀ᶠ v in 𝓝 q, v.1 ∈ Metric.ball q.1 ρ :=
    continuousAt_fst.eventually (Metric.ball_mem_nhds _ hρ)
  have h₂ : ∀ᶠ v in 𝓝 q, F v ∈ Metric.ball (F q) ρ :=
    hf.continuousAt.eventually (Metric.ball_mem_nhds _ hρ)
  obtain ⟨V,hv',ho,hq⟩ := _root_.mem_nhds_iff.mp
    (((he.and hf.eventually_analyticAt).and h₁).and h₂)
  have hb {v : ℂ × ℂ} (h : v ∈ V) {c : ℂ} (hc : c ∈ Metric.ball (F q) ρ) :
      (v.1,c) ∈ W := by
    apply (hu _).2
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨(Metric.mem_ball.mp (hv' h).1.2).trans (by linarith only [hr',hρ]),
      (Metric.mem_ball.mp hc).trans (by linarith only [hr',hρ])⟩
  refine ⟨ρ,(L:ℝ)+1,H,V,hρ,by simp,hH,ho.mem_nhds hq,ho,?_,fun _ h => (hv' h).1.2,?_⟩
  · exact fun _ h => (hv' h).1.1.2.continuousAt.continuousWithinAt
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨hg,hg'⟩ := vertical_slice_approx hρ ha (by linarith : ρ < 11*ρ) (hv' hw).2
  refine ⟨_,hg,hg',fun v h => ?_⟩
  have hd := hl.dist_le_mul _ (hb h (hv' h).2) _ (hb h (hv' hw).2)
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm,dist_eq_norm,
    (show φ (v.1,F v) = v.2 from (hv' h).1.1.1)] at hd
  change ‖v.2 + -φ (q.1 + ρ * traceZoom q.1 ρ v.1,F w)‖ ≤ _
  rw [trace_zoom_inv q.1 v.1 hρ]
  exact hd.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end BandGap

end Directions
