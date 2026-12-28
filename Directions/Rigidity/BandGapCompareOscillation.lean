module

public import Directions.Rigidity.BandGapCompareSigned

/-!
# Sandwiching an intermediate signed window by nearby scales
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


theorem left_gap [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hst : s ≤ t) (hr : 0 < r) :
    leftRatio γ v s r ≤ leftRatio γ v t r ∧
    leftRatio γ v t r - leftRatio γ v s r ≤
      massRatio (window γ v) t r - massRatio (window γ v) s r := by
  have h₀ : 0 ≤ window γ v r := measureReal_nonneg
  have h₁ := side_mono γ v true (mul_le_mul_of_nonneg_right hst hr.le)
  have h₂ := side_mono γ v false (mul_le_mul_of_nonneg_right hst hr.le)
  refine ⟨div_le_div_of_nonneg_right h₂ h₀,?_⟩
  rw [leftRatio,leftRatio,massRatio,massRatio,← sub_div,← sub_div]
  apply div_le_div_of_nonneg_right _ h₀
  linarith [window_split γ v (t*r),window_split γ v (s*r)]

theorem left_middle_bound [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hr : 0 < r) (hp : 0 < window γ v r) (hl : l ≤ s) (hh : s ≤ h)
    (h₁ : d-e < massRatio (window γ v) l r)
    (h₂ : massRatio (window γ v) h r < d+e)
    (ha : d-e < a) (hb : a < d+e)
    (hu : leftRatio γ v l r ≤ a*share γ v r + e)
    (hd : a*share γ v r ≤ leftRatio γ v h r + e) :
    |leftRatio γ v s r - d*share γ v r| < 4*e := by
  obtain ⟨h₃,_⟩ := left_gap (γ:=γ) (v:=v) hl hr
  obtain ⟨h₄,_⟩ := left_gap (γ:=γ) (v:=v) hh hr
  have h₅ := (left_gap (γ:=γ) (v:=v) (hl.trans hh) hr).2
  have he : 0 < e := by linarith
  have hs := share_nonneg γ v r
  have he' := mul_le_of_le_one_right he.le (share_le hp)
  rw [abs_lt]
  constructor <;> linarith [mul_le_mul_of_nonneg_right ha.le hs,
    mul_le_mul_of_nonneg_right hb.le hs]

end BandGap

end Directions
