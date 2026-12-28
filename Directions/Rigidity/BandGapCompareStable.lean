module

public import Directions.Rigidity.BandGapCompareOscillation

/-!
# A continuous comparison scale gives a stable reversed side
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


theorem stable_limits [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hf : LinearFloor (window γ v)) (hm : RegularMass (window γ v))
    (hs : s ∈ BetweenScales γ v) (hc : RatioContinuous (window γ v) s) :
    upperRatio (window γ v) s = lowerRatio (window γ v) s := by
  refine ratios_agree hm hs.1 hc fun l h hl hl' hh => ?_
  exact between_squeezes hf (hs.2 l h hl hl' hh) hl (hs.1.trans hh)

theorem stable_signed [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hf : LinearFloor (window γ v)) (hm : RegularMass (window γ v))
    (hs : s ∈ BetweenScales γ v) (hc : RatioContinuous (window γ v) s)
    (hu : upperRatio (window γ v) s = d) (hd : lowerRatio (window γ v) s = d) :
    Tendsto (fun r => leftRatio γ v s r - d*share γ v r) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := ε/4
  have he : 0 < e := by positivity
  obtain ⟨l,h,hp,hl,hh,h₁,h₂⟩ := scales_beside hs.1 hc.2 hc.1
    (show d-e < lowerRatio (window γ v) s by linarith)
    (show upperRatio (window γ v) s < d+e by linarith)
  obtain ⟨a,ha,hb,hx⟩ := witness_signed_ratio hf hm
    (hs.2 l h hp hl hh) hp (hs.1.trans hh)
  have ha' : d-e < a := h₁.trans_le ((liminf_le_limsup (ratio_upper_bound hm l)
    (ratio_lower_bound hm l)).trans ha)
  have hb' : a < d+e := (hb.trans (liminf_le_limsup (ratio_upper_bound hm h)
    (ratio_lower_bound hm h))).trans_lt h₂
  filter_upwards [hm.pos,self_mem_nhdsWithin,hx e he,
    eventually_lt_of_lt_liminf h₁ (ratio_lower_bound hm l),
    eventually_lt_of_limsup_lt h₂ (ratio_upper_bound hm h)]
    with r hr hr' hq h₁' h₂'
  rw [Real.dist_eq,sub_zero,show ε = 4*e by dsimp [e]; ring]
  exact left_middle_bound hr' hr hl.le hh.le h₁' h₂' ha' hb' hq.1 hq.2

end BandGap

end Directions
