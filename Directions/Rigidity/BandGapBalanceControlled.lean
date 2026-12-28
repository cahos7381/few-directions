module

public import Directions.Rigidity.BandGapBalanceWindows

/-!
# The two monotone sides control the right fraction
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


theorem share_mul (hr : 0 < window γ v r) :
    share γ v r * window γ v r = side γ v true r :=
  div_mul_cancel₀ _ hr.ne'

theorem share_nonneg (γ : Measure ℝ) (v r : ℝ) : 0 ≤ share γ v r :=
  div_nonneg (side_nonnegative _ _ _ _) measureReal_nonneg

theorem share_le [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hr : 0 < window γ v r) : share γ v r ≤ 1 := by
  apply (div_le_iff₀ hr).mpr
  rw [one_mul]
  linarith [window_split γ v r,side_nonnegative γ v r false]

theorem share_controlled (γ : Measure ℝ) [IsFiniteMeasure γ] [NullSingletonClass γ] (v : ℝ) :
    ControlledShare (window γ v) (share γ v) := by
  intro s t hst hs ht
  have h₁ := side_mono γ v true hst
  have h₂ := side_mono γ v false hst
  have h₃ := window_mono γ v hst
  have hu := share_nonneg γ v t
  have hv := share_le ht
  apply le_of_mul_le_mul_right _ hs
  rw [show |share γ v s - share γ v t| * window γ v s =
    |(share γ v s - share γ v t)*window γ v s| by rw [abs_mul,abs_of_pos hs],
    sub_mul,sub_mul,share_mul hs,div_mul_cancel₀ _ hs.ne',one_mul,abs_le]
  constructor <;> linarith [mul_nonneg (sub_nonneg.mpr h₃) hu,
    mul_le_of_le_one_right (sub_nonneg.mpr h₃) hv,share_mul ht,
    window_split γ v s,window_split γ v t]

end BandGap

end Directions
