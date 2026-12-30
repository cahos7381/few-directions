module

public import Addenda.Limits.BandGapTraceLogTransfer

/-!
# Removing the cutoff also gives the infinite value at equality
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric Wolff
open scoped Topology ENNReal

variable {μ : Measure ℂ} {p z w x y c : ℂ} {r t d R M A δ ε : ℝ}
    {K E S T : Set ℂ} {f : ℂ → ℂ}

variable {b g : ℂ → ℝ} {B : ℝ}

variable {C H : ℝ}


theorem damped_neg_limit (f : ℂ → ℂ) (c p : ℂ) :
    Tendsto (fun n => ENNReal.ofReal (dampedNeg f c (tick n) p))
      atTop (𝓝 (negativeLogKernel c (f p))) := by
  by_cases h : f p = c
  · have hu : Tendsto (fun n => - Real.log (tick n)) atTop atTop :=
      tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp tick_tends)
    have he : Tendsto (fun n => max 0 (-Real.log (tick n))) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_max_right ..) hu
    simp only [negativeLogKernel,h,ite_true,dampedNeg,sub_self,norm_zero,add_zero,neglog]
    exact ENNReal.tendsto_ofReal_atTop.comp he
  have hp : ‖f p-c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have ht : Tendsto tick atTop (𝓝 0) := tendsto_nhdsWithin_iff.mp tick_tends |>.1
  have hv := ht.add_const ‖f p-c‖
  rw [zero_add] at hv
  have hh := ENNReal.tendsto_ofReal
    ((tendsto_const_nhds (x := (0:ℝ))).max (hv.log hp).neg)
  rw [ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_right zero_le] at hh
  rw [negativeLogKernel,ite_eq_right h,norm_sub_rev c]
  exact hh

end BandGap

end Directions
