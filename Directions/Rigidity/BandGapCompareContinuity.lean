module

public import Directions.Rigidity.BandGapCompareEnvelope

/-!
# Agreement of the envelopes outside a countable set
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


theorem squeeze_envelope (hm : RegularMass m) (hc : Squeezes m l h d) :
    upperRatio m l ≤ d ∧ d ≤ lowerRatio m h := by
  constructor
  · refine le_of_forall_pos_le_add fun ε he => ?_
    exact limsup_le_of_le (ratio_lower_bound hm l).isCoboundedUnder_le
      ((hc ε he).mono fun _ hu => hu.1.le)
  refine le_of_forall_pos_le_add fun ε he => ?_
  apply sub_le_iff_le_add.mp
  exact le_liminf_of_le (ratio_upper_bound hm h).isCoboundedUnder_ge
    ((hc ε he).mono fun _ hu => hu.2.le)

theorem scales_beside {f g : ℝ → ℝ} (hs : 0 < s)
    (hf : ContinuousAt f s) (hg : ContinuousAt g s)
    (ha : a < f s) (hb : g s < b) :
    ∃ l h : ℝ, 0 < l ∧ l < s ∧ s < h ∧ a < f l ∧ g h < b := by
  have hl : ∀ᶠ x in 𝓝[<] s, 0 < x ∧ a < f x := by
    exact ((eventually_gt_nhds hs).and (hf.tendsto.eventually_const_lt ha)).filter_mono
      nhdsWithin_le_nhds
  have hh : ∀ᶠ x in 𝓝[>] s, g x < b :=
    (hg.tendsto.eventually_lt_const hb).filter_mono nhdsWithin_le_nhds
  obtain ⟨l,⟨hl₁,hl₂⟩,hl₃⟩ := (hl.and self_mem_nhdsWithin).exists
  obtain ⟨h,hh₁,hh₂⟩ := (hh.and self_mem_nhdsWithin).exists
  exact ⟨l,h,hl₁,hl₃,hh₂,hl₂,hh₁⟩

def RatioContinuous (m : ℝ → ℝ) (s : ℝ) :=
  ContinuousAt (upperRatio m) s ∧ ContinuousAt (lowerRatio m) s

theorem ratio_continuous_off_countable (hm : RegularMass m) :
    {s | ¬ RatioContinuous m s}.Countable := by
  refine (((upper_ratio_mono hm).countable_not_continuousAt).union
    (lower_ratio_mono hm).countable_not_continuousAt).mono ?_
  intro s hs
  exact not_and_or.mp hs

theorem ratios_agree (hm : RegularMass m) (hs : 0 < s)
    (hc : RatioContinuous m s)
    (ht : ∀ l h, 0 < l → l < s → s < h → ∃ d, 0 < d ∧ Squeezes m l h d) :
    upperRatio m s = lowerRatio m s := by
  refine le_antisymm ?_ (liminf_le_limsup (ratio_upper_bound hm s) (ratio_lower_bound hm s))
  by_contra! hlt
  obtain ⟨a,ha,ha'⟩ := exists_between hlt
  obtain ⟨l,h,hp,hl,hh,hl',hh'⟩ := scales_beside hs hc.1 hc.2 ha' ha
  obtain ⟨d,_,hd⟩ := ht l h hp hl hh
  have he := squeeze_envelope hm hd
  exact (hl'.trans_le (he.1.trans he.2)).not_ge hh'.le

end BandGap

end Directions
