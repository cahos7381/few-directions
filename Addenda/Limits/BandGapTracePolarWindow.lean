module

public import Addenda.Limits.BandGapTracePolarGraph

/-!
# An analytic target in a uniformly invertible chart cannot be polar on a positive set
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


theorem polar_window_null (μ : Measure ℂ) [IsFiniteMeasure μ] (hρ : 0 < ρ)
    (hL : 1 ≤ L) (hH : 0 ≤ H) (ho : IsOpen U) (hf : ContinuousOn F U)
    (ha : ∀ c ∈ F '' U, ∃ g : ℂ → ℂ, squareApprox g ∧ (∀ z ∈ Q 4, ‖g z‖ ≤ H) ∧
        ∀ v ∈ U, ‖v.2 + g (traceZoom a ρ v.1)‖ ≤ L * ‖F v - c‖)
    (hs : MeasurableSet T) (hp : logPolar T) : μ (polarWindow μ a ρ F U T) = 0 := by
  by_contra hn
  have ht : polarWindow μ a ρ F U T ⊆ traceSites μ (traceValue μ) := fun _ h => h.2.1
  obtain ⟨E,he,hc,hm,hl,hu⟩ := trace_piece (trace_value_measurable μ)
    (polar_window_measurable μ a ρ ho hf hs) ht (pos_iff_ne_zero.mpr hn)
  let g := U.piecewise F (fun _ => 0)
  let h := g ∘ polarGraph μ a ρ
  have hg : Measurable g := hf.measurable_piecewise continuousOn_const ho.measurableSet
  have hh : Measurable h := hg.comp (polar_graph_measurable μ a ρ)
  have hq : ContinuousOn h E := by
    have hy : ContinuousOn g U := hf.congr (fun x hx => Set.piecewise_eq_of_mem _ _ _ hx)
    exact hy.comp (polar_graph_continuous μ a ρ hc hl hu) fun _ hz => (he hz).2.2.1
  have hw (p : ℂ) (h : p ∈ E) : g (polarGraph μ a ρ p) = F (polarGraph μ a ρ p) :=
    Set.piecewise_eq_of_mem _ _ _ (he h).2.2.1
  have hb (p : ℂ) (h : p ∈ E) : ‖p‖ ≤ 1 := by
    simpa only [dist_zero_right] using (Metric.mem_ball.mp (he h).1).le
  have hi : h '' E ⊆ T := by
    rintro _ ⟨p,hp,rfl⟩
    change g (polarGraph μ a ρ p) ∈ T
    rw [hw p hp]
    exact (he hp).2.2.2
  have hp' : logPolar (h '' E) := fun K hk => hp K (hk.trans hi)
  refine (polar_target_nonpolar hc hm hb (trace_value_measurable μ)
    hl hu hH hL hh hq ?_) hp'
  intro c hc'
  obtain ⟨p,hp,rfl⟩ := hc'
  obtain ⟨u,h₁,h₂,h₃⟩ := ha (h p) ⟨_,(he hp).2.2.1,(hw p hp).symm⟩
  refine ⟨u,h₁,h₂,fun z hz => ?_⟩
  have hd := h₃ (polarGraph μ a ρ z) (he hz).2.2.1
  have hk : traceZoom a ρ (polarGraph μ a ρ z).1 = z := by
    have hn : (ρ:ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    rw [traceZoom,polarGraph]
    exact (show (a+ρ*z-a) / (ρ:ℂ) = z by rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hn])
  rw [hk,← hw z hz] at hd
  exact hd

end BandGap

end Directions
