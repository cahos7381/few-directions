module

public import Directions.Rigidity.BandGapSightStripBound

/-!
# Negligibility of nearby targets without disintegrating the parallel lines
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


theorem near_negligible [IsFiniteMeasure μ] [IsFiniteMeasure γ]
    [NullSingletonClass γ] [IsFiniteMeasure σ] (hf : FlatAngle γ v)
    (hq : OnSlope p v q) (hd : XDiffuse σ) (hn : ObserverNormal μ γ v q σ) :
    NearNegligible μ γ v p := by
  intro ε hε
  let t := 4/|q.re-p.re|
  have ht : 0 < t := div_pos (by norm_num) (observer_distance hq)
  obtain ⟨I,hI,hsmall⟩ := small_tube hd p.re (div_pos hε ht)
  obtain ⟨u,hu,hi⟩ := tube_radius hI
  have hw := (flat_observer hf ht hn I).eventually_lt_const ((lt_div_iff₀ ht).mp hsmall)
  refine ⟨min u (|q.re-p.re|/2),lt_min hu (half_pos (observer_distance hq)),?_⟩
  filter_upwards [hw,hf.1,self_mem_nhdsWithin] with s hs hpos hs'
  exact (strip_bound μ hq hs' (min_le_right _ _) (fun y hy =>
    hi y (hy.trans (min_le_left _ _)))).trans ((div_lt_iff₀ hpos).mp hs).le

theorem near_of_normal_targets [IsFiniteMeasure μ] [IsFiniteMeasure γ]
    [NullSingletonClass γ] (hf : FlatAngle γ v) (hρ : ρ ≠ 0)
    (h : ∀ᵐ q ∂ρ, OnSlope p v q ∧
      ∃ σ, IsFiniteMeasure σ ∧ XDiffuse σ ∧ ObserverNormal μ γ v q σ) :
    NearNegligible μ γ v p := by
  obtain ⟨q,_,hq,σ,hf',hd,hn⟩ := pick_of_ae
    (pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr hρ)) h
  exact near_negligible hf hq hd hn

end BandGap

end Directions
