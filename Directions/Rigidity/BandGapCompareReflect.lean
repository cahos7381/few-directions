module

public import Directions.Rigidity.BandGapCompareStable

/-!
# A regular comparison scale reverses the right-hand fraction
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


theorem share_norm_bound [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hp : WindowPositive γ v) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] 0) ((fun x => ‖x‖) ∘ share γ v) := by
  apply isBoundedUnder_of_eventually_le (a:=1)
  filter_upwards [hp] with r hr
  rw [Function.comp_apply,Real.norm_of_nonneg (share_nonneg γ v r)]
  exact share_le hr

theorem flip_of_signed [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hp : WindowPositive γ v) (hs : 0 < s) (hd : 0 < d)
    (ht : Tendsto (massRatio (window γ v) s) (𝓝[>] 0) (𝓝 d))
    (hx : Tendsto (fun r => leftRatio γ v s r - d*share γ v r) (𝓝[>] 0) (𝓝 0)) :
    FlipSide (share γ v) (Real.log s) := by
  have hu := ht.sub_const d
  rw [sub_self] at hu
  have h₁ := hu.zero_mul_isBoundedUnder_le (share_norm_bound hp)
  have h₂ := (tendsto_const_nhds (x:=(1:ℝ))).sub ((hx.sub h₁).div ht hd.ne')
  rw [sub_zero,zero_div,sub_zero] at h₂
  unfold FlipSide
  rw [Real.exp_log hs]
  refine h₂.congr' ?_
  filter_upwards [hp,(radius_change hs).eventually hp] with r hr hr'
  simp only [Pi.div_apply,massRatio,leftRatio,share]
  field_simp
  rw [window_split γ v (s*r)]
  ring

theorem stable_reflection [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hf : LinearFloor (window γ v)) (hm : RegularMass (window γ v))
    (hs : s ∈ BetweenScales γ v) (hc : RatioContinuous (window γ v) s) :
    Real.log s ∈ Reflections (window γ v) (share γ v) := by
  have h := stable_limits hf hm hs hc
  have ht := tendsto_of_liminf_eq_limsup rfl h (ratio_upper_bound hm s) (ratio_lower_bound hm s)
  have hd := lower_ratio_positive hm hs.1
  refine ⟨⟨Real.log (lowerRatio (window γ v) s),?_⟩,flip_of_signed hm.pos hs.1 hd ht (stable_signed hf hm hs hc h rfl)⟩
  unfold Scale
  rw [Real.exp_log hs.1,Real.exp_log hd]
  exact ht

end BandGap

end Directions
