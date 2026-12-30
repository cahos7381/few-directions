module

public import Addenda.Limits.BandGapTraceCurveImplicit

/-!
# Finite vertical order reduces the relation to a countable family of regular implicit equations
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


theorem trace_jet_eq_local (hf : AnalyticAt ℂ F (p,w)) (n : ℕ) :
    iteratedDeriv n (fun v => F (p,v)) w = traceVerticalJet F n (p,w) := by
  induction n generalizing w with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hc : ContinuousAt (fun v => (p,v)) w := continuousAt_const.prodMk continuousAt_id
    have he : iteratedDeriv n (fun v => F (p,v)) =ᶠ[𝓝 w]
        fun v => traceVerticalJet F n (p,v) :=
      (hc.eventually hf.eventually_analyticAt).mono fun _ h => ih h
    exact he.deriv_eq.trans (trace_vertical_deriv (trace_jet_analytic hf n))

theorem trace_jet_regular (hf : AnalyticAt ℂ F (p,w)) (hz : F (p,w) = 0)
    (hn : ¬ ∀ᶠ v in 𝓝 w, F (p,v) = 0) :
    ∃ n : ℕ, traceVerticalJet F n (p,w) = 0 ∧ traceVertical (traceVerticalJet F n) (p,w) ≠ 0 := by
  let g := fun v => F (p,v)
  have hg : AnalyticAt ℂ g w :=
    hf.comp (f := fun v => (p,v)) (x := w) (analyticAt_const.prod analyticAt_id)
  have he : analyticOrderAt g w ≠ ⊤ := mt analyticOrderAt_eq_top.mp hn
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp he
  obtain ⟨ha,hb⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hg).mp hk.symm
  cases k with
  | zero =>
    rw [iteratedDeriv_zero] at hb
    exact (hb hz).elim
  | succ n =>
    refine ⟨n,(trace_jet_eq_local hf n).symm.trans (ha n (Nat.lt_succ_self n)),fun h => ?_⟩
    exact hb ((trace_jet_eq_local hf (n+1)).trans h)

theorem finite_vertical_graph_null (μ : Measure ℂ) [IsFiniteMeasure μ] (F : ℂ × ℂ → ℂ) :
    μ (graphSites μ {q | AnalyticAt ℂ F q ∧ F q = 0 ∧
      ¬ ∀ᶠ v in 𝓝 q.2, F (q.1,v) = 0}) = 0 := by
  have hm := measure_iUnion_null (fun n => regular_graph_null μ (traceVerticalJet F n))
  refine measure_mono_null ?_ hm
  rintro p ⟨hd,c,⟨hf,hz,hn⟩,ht⟩
  obtain ⟨n,ha,hb⟩ := trace_jet_regular hf hz hn
  exact Set.mem_iUnion.mpr ⟨n,hd,c,⟨trace_jet_analytic hf n,ha,hb⟩,ht⟩

end BandGap

end Directions
