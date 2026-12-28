module

public import Directions.Rigidity.BandGapSightFlatWindow

/-!
# A same-line observer sees a narrow strip through a bounded slope window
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


def nearStrip (p : ℂ) (v u s : ℝ) :=
  {z : ℂ | |z.re-p.re| ≤ u ∧ |z.im-p.im-v*(z.re-p.re)| ≤ 2*s}

def NearNegligible (μ : Measure ℂ) (γ : Measure ℝ) (v : ℝ) (p : ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∃ u : ℝ, 0 < u ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
    μ.real (nearStrip p v u s) ≤ ε * window γ v s

theorem observer_distance (hq : OnSlope p v q) : 0 < |q.re-p.re| :=
  abs_pos.mpr (sub_ne_zero.mpr hq.1)

theorem slope_transfer (hq : OnSlope p v q) (hz : z.re ≠ q.re) :
    slope q z - v = (z.im-p.im-v*(z.re-p.re))/(z.re-q.re) := by
  rw [sight_slope hz,on_slope_eq hq]
  field_simp
  ring

theorem strip_slope (hq : OnSlope p v q) (hs : 0 < s)
    (hu : u ≤ |q.re-p.re|/2) (hz : z ∈ nearStrip p v u s) :
    |slope q z-v| ≤ 4/|q.re-p.re| * s := by
  have hd := observer_distance hq
  have hm : |q.re-p.re|/2 ≤ |z.re-q.re| := by
    have he := abs_sub_le q.re z.re p.re
    rw [abs_sub_comm q.re z.re] at he
    linarith [hz.1]
  have hp : 0 < |z.re-q.re| := by linarith
  rw [slope_transfer hq (sub_ne_zero.mp (abs_pos.mp hp)),abs_div]
  apply (div_le_iff₀ hp).mpr
  refine hz.2.trans ?_
  calc
    2*s = 4/|q.re-p.re| * s * (|q.re-p.re|/2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

end BandGap

end Directions
