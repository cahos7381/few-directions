module

public import Directions.Classification.Escape28Tight

/-!
# Uniformly small moving strips at one fixed positive scale
-/

@[expose] public section
noncomputable section

open Finset Complex MeasureTheory Filter
open scoped Classical Topology ENNReal

namespace Directions.BandGap.Escape28

variable {P : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {B c : ℝ}

theorem Limit.sparse (h : Limit P μ Λ B c) {N : ℕ} (hn : 0 < N) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop, Sparse (P i) r ((P i).card/N) := by
  have := h.probability
  by_contra hh
  have hbad (j : ℕ) : ∃ i : ℕ, j ≤ i ∧ ¬ Sparse (P i) (grain j) ((P i).card/N) := by
    have hf : ¬ ∀ᶠ i in atTop, Sparse (P i) (grain j) ((P i).card/N) :=
      fun hx => hh ⟨_,(grain_range j).1,hx⟩
    exact (frequently_atTop.mp (not_eventually.mp hf)) j
  choose φ hφ hg using hbad
  have hlim : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  unfold Sparse at hg
  push Not at hg
  choose u hu x hx he using hg
  have hw (i : ℕ) : (u i,x i) ∈ Metric.sphere (0:ℂ) 1 ×ˢ Metric.closedBall (0:ℂ) B := by
    simp only [Set.mem_prod,Metric.mem_sphere,Metric.mem_closedBall,dist_zero_right]
    exact ⟨hu i,h.bounded _ _ (hx i)⟩
  obtain ⟨⟨v,p⟩,hp,ψ,hψ,hz⟩ := ((isCompact_sphere (0:ℂ) 1).prod
    (isCompact_closedBall (0:ℂ) B)).tendsto_subseq hw
  have hv : ‖v‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hp.1
  let Q := fun i => P (φ (ψ i))
  let A := fun i => (Q i).filter fun z =>
    |det (u (ψ i)) z - det (u (ψ i)) (x (ψ i))| ≤ grain (ψ i)
  have hmass (i) : ((Q i).card:ℝ) ≤ (N:ℝ)*(A i).card := by
    have hl : (Q i).card/N < (A i).card := he (ψ i)
    have hm := (Nat.div_lt_iff_lt_mul hn).mp hl
    rw [mul_comm] at hm
    exact_mod_cast hm.le
  have ha : Captured A (rayLine p (code v)) := by
    intro σ hσ y hy z hy'
    have hz' := hz.comp hσ.tendsto_atTop
    have ht : Tendsto (fun j => |det (u (ψ (σ j))) (y j) -
        det (u (ψ (σ j))) (x (ψ (σ j)))|) atTop (𝓝 |det v z-det v p|) := by
      have hh : Continuous (fun e : (ℂ × ℂ) × ℂ =>
          |det e.1.1 e.2 - det e.1.1 e.1.2|) := by unfold det; fun_prop
      exact (hh.tendsto ((v,p),z)).comp (hz'.prodMk_nhds hy')
    have hs := le_of_tendsto_of_tendsto ht
      ((grain_limit.comp hψ.tendsto_atTop).comp hσ.tendsto_atTop)
      (Eventually.of_forall fun i => (mem_filter.mp (hy i)).2)
    exact (rayLine_det hv).mpr (sub_eq_zero.mp (abs_nonpos_iff.mp hs))
  have hl : EmpiricalLimit Q μ := fun f hf => ((h.limit f hf).comp hlim).comp hψ.tendsto_atTop
  have hm := captured_mass (fun i => h.nonempty (φ (ψ i))) hl
    (fun i => h.bounded (φ (ψ i))) (rayLine_closed p (code v))
    (fun _ => filter_subset _ _) ha (by positivity : (0:ℝ) < N) hmass
  norm_num [measureReal_def,h.line p (code v)] at hm

end Directions.BandGap.Escape28
