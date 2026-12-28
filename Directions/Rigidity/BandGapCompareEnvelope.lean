module

public import Directions.Rigidity.BandGapCompareBounds

/-!
# Monotone upper and lower scaling functions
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


structure RegularMass (m : ℝ → ℝ) : Prop where
  pos : PositiveNear m
  mono : Monotone m
  nonneg : ∀ r, 0 ≤ m r
  doubling : DoublingWindow m

theorem regular_of_between [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hf : LinearFloor (window γ v)) (he : ¬ (BetweenScales γ v).Countable) :
    RegularMass (window γ v) :=
  ⟨floor_positive hf,window_mono γ v,fun _ => measureReal_nonneg,between_doubling hf he⟩

def upperRatio (m : ℝ → ℝ) (t : ℝ) := limsup (massRatio m t) (𝓝[>] 0)
def lowerRatio (m : ℝ → ℝ) (t : ℝ) := liminf (massRatio m t) (𝓝[>] 0)

theorem ratio_upper_bound (hm : RegularMass m) (s : ℝ) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (massRatio m s) :=
  mass_ratio_bounded hm.pos hm.mono hm.doubling s

theorem ratio_lower_bound (hm : RegularMass m) (s : ℝ) :
    IsBoundedUnder (· ≥ ·) (𝓝[>] 0) (massRatio m s) :=
  isBoundedUnder_of_eventually_ge (a:=0) (Eventually.of_forall fun _ =>
    div_nonneg (hm.nonneg _) (hm.nonneg _))

theorem ratio_mono (hm : RegularMass m) (hst : s ≤ t) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), massRatio m s r ≤ massRatio m t r := by
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact div_le_div_of_nonneg_right
    (hm.mono (mul_le_mul_of_nonneg_right hst (show 0 < r from hr).le)) (hm.nonneg _)

theorem upper_ratio_mono (hm : RegularMass m) : Monotone (upperRatio m) :=
  fun s t hst => limsup_le_limsup (ratio_mono hm hst)
    (ratio_lower_bound hm s).isCoboundedUnder_le (ratio_upper_bound hm t)

theorem lower_ratio_mono (hm : RegularMass m) : Monotone (lowerRatio m) :=
  fun s t hst => liminf_le_liminf (ratio_mono hm hst)
    (ratio_lower_bound hm s) (ratio_upper_bound hm t).isCoboundedUnder_ge

theorem lower_ratio_positive (hm : RegularMass m) (hs : 0 < s) : 0 < lowerRatio m s := by
  obtain ⟨K,hK,h⟩ := mass_ratio_lower hm.pos hm.mono hm.doubling hs
  exact hK.trans_le (le_liminf_of_le (ratio_upper_bound hm s).isCoboundedUnder_ge h)

end BandGap

end Directions
