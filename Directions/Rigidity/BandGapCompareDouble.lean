module

public import Directions.Rigidity.BandGapCompareSqueeze

/-!
# One nontrivial comparison scale forces a finite doubling bound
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

variable {x y z a b : ℝ} {m g : ℝ → ℝ}

variable {l h d e : ℝ} {A B : Bool → ℝ → ℝ}


def BoundedScale (m : ℝ → ℝ) (t : ℝ) :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), m (t*r) ≤ K * m r

def DoublingWindow (m : ℝ → ℝ) := ∃ t : ℝ, 1 < t ∧ BoundedScale m t

theorem squeeze_double_left (hm : PositiveNear m) (hs : Squeezes m l h d)
    (hd : 0 < d) (hl : 1 < l) : DoublingWindow m := by
  refine ⟨l,hl,d+1,by positivity,?_⟩
  filter_upwards [hm,hs 1 (by norm_num)] with r hr hh
  exact ((div_lt_iff₀ hr).mp hh.1).le

theorem squeeze_double_right (hm : PositiveNear m) (hs : Squeezes m l h d)
    (hd : 0 < d) (hp : 0 < h) (hh : h < 1) : DoublingWindow m := by
  have ha : 0 < d-d/2 := by linarith
  have ht := radius_change (inv_pos.mpr hp)
  refine ⟨h⁻¹,(one_lt_inv₀ hp).mpr hh,(d-d/2)⁻¹,inv_pos.mpr ha,?_⟩
  filter_upwards [ht.eventually hm,ht.eventually (hs (d/2) (by positivity))]
    with r hr hx
  have hy := ((lt_div_iff₀ hr).mp hx.2).le
  rw [mul_inv_cancel_left₀ hp.ne'] at hy
  exact (le_inv_mul_iff₀ ha).mpr hy

theorem between_doubling [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hf : LinearFloor (window γ v)) (he : ¬ (BetweenScales γ v).Countable) :
    DoublingWindow (window γ v) := by
  obtain ⟨s,hs,hs'⟩ : ∃ s ∈ BetweenScales γ v, s ≠ 1 := by
    by_contra! ha
    exact he ((Set.countable_singleton 1).mono fun _ hx => ha _ hx)
  have hp := hs.1
  rcases hs'.lt_or_gt with hlt|hgt
  · obtain ⟨d,hd,h⟩ := between_squeezes hf
      (hs.2 (s/2) ((s+1)/2) (by positivity) (by linarith) (by linarith))
      (by positivity) (by positivity)
    exact squeeze_double_right (floor_positive hf) h hd (by positivity) (by linarith)
  obtain ⟨d,hd,h⟩ := between_squeezes hf
    (hs.2 ((s+1)/2) (s+1) (by positivity) (by linarith) (by linarith))
    (by positivity) (by positivity)
  exact squeeze_double_left (floor_positive hf) h hd (by linarith)

end BandGap

end Directions
