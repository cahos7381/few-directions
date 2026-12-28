module

public import Directions.Rigidity.BandGapDifferentiateObserver

/-!
# Right continuity of all closed observer windows
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {γ : Measure ℝ} {v w r s t u β c : ℝ}

variable {μ ρ σ : Measure ℂ} {p q z : ℂ} {x y l h : ℝ}

variable {ν : Measure ℝ} {k : ℝ → ENNReal} {f : ℝ → ℝ} {I : XInterval}

variable {κ : ℂ × ℝ → Measure ℂ}


theorem half_right_inter (v r : ℝ) (i : Bool) :
    (⋂ t > r, halfInterval v i t) = halfInterval v i r := by
  ext x
  simp only [Set.mem_iInter,half_iff]
  constructor
  · intro h
    refine ⟨(h (r+1) (by linarith)).1,?_⟩
    by_contra! hlt
    obtain ⟨t,ht,ht'⟩ := exists_between hlt
    exact ht'.not_ge (h t ht).2
  rintro ⟨h₁,h₂⟩ t ht
  exact ⟨h₁,h₂.trans ht.le⟩

theorem side_right (γ : Measure ℝ) [IsFiniteMeasure γ] (v : ℝ) (i : Bool) (r : ℝ) :
    Tendsto (side γ v i) (𝓝[>] r) (𝓝 (side γ v i r)) := by
  have hm : Monotone (halfInterval v i) := by
    intro a b hab x hx
    rw [half_iff] at hx ⊢
    exact ⟨hx.1,hx.2.trans hab⟩
  have he := tendsto_measure_biInter_gt (μ:=γ) (a:=r)
    (fun t _ => (half_interval_measurable v i t).nullMeasurableSet)
    (fun _ _ _ hab => hm hab) ⟨r+1,by linarith,measure_ne_top _ _⟩
  rw [half_right_inter] at he
  simp_rw [funext (side_eq γ v i)]
  exact (ENNReal.tendsto_toReal (measure_ne_top γ _)).comp he

theorem window_right (γ : Measure ℝ) [IsFiniteMeasure γ] [NullSingletonClass γ]
    (v r : ℝ) : Tendsto (window γ v) (𝓝[>] r) (𝓝 (window γ v r)) := by
  have h := (side_right γ v true r).add (side_right γ v false r)
  rw [← window_split] at h
  exact h.congr' (Eventually.of_forall fun t => (window_split γ v t).symm)

theorem observer_right (μ : Measure ℂ) [IsFiniteMeasure μ]
    (p : ℂ) (I : XInterval) (v : ℝ) (i : Bool) (r : ℝ) :
    Tendsto (observerWindow μ p I v i) (𝓝[>] r) (𝓝 (observerWindow μ p I v i r)) := by
  have : IsFiniteMeasure (tubeSlopes μ p I) := by unfold tubeSlopes; infer_instance
  rw [observer_side]
  exact side_right _ _ _ _

end BandGap

end Directions
