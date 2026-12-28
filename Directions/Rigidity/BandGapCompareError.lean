module

public import Directions.Rigidity.BandGapCompareContinuity

/-!
# Error transfer between signed windows after a fixed rescaling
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


theorem ratio_norm_bound (hm : RegularMass m) (t : ℝ) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] 0) ((fun x => ‖x‖) ∘ massRatio m t) := by
  have he : ((fun x => ‖x‖) ∘ massRatio m t) = massRatio m t := by
    funext r
    rw [Function.comp_apply,Real.norm_of_nonneg
      (show 0 ≤ massRatio m t r from div_nonneg (hm.nonneg _) (hm.nonneg _))]
  rw [he]
  exact ratio_upper_bound hm t

def leftRatio (γ : Measure ℝ) (v t r : ℝ) :=
  side γ v false (t*r) / window γ v r

theorem left_density_error (hm : RegularMass (window γ v)) (hb : SideDensity γ v B b)
    (ht : 0 < t) : Tendsto
    (fun r => B false (t*r) / window γ v r - b * leftRatio γ v t r)
    (𝓝[>] 0) (𝓝 0) := by
  have h := ((hb false).comp (radius_change ht)).zero_mul_isBoundedUnder_le
    (ratio_norm_bound hm t)
  refine h.congr' ?_
  filter_upwards [(radius_change ht).eventually hm.pos] with r hr
  rw [Function.comp_apply,massRatio,div_mul_div_cancel₀ hr.ne',sub_div,mul_div_assoc,leftRatio]

theorem right_density_error (ha : SideDensity γ v A a) :
    Tendsto (fun r => A true r / window γ v r - a * share γ v r) (𝓝[>] 0) (𝓝 0) := by
  refine (ha true).congr' (Eventually.of_forall fun r => ?_)
  simp only [sub_div,mul_div_assoc,share]

def SignedSqueezes (γ : Measure ℝ) (v l h d : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0:ℝ),
    leftRatio γ v l r ≤ d*share γ v r + ε ∧
    d*share γ v r ≤ leftRatio γ v h r + ε

end BandGap

end Directions
