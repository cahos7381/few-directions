module

public import Lift30.Local.LocalTailMean

/-! # Both tails of the random spatial scale

The inverse multiplier at rank i equals the multiplier at rank -i
after moving the origin. This identity holds for every normed field. -/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift
open Rank

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedField E] [MeasurableSpace E]
  {μ : Measure Ω} {F : Flow Ω} {V : Ω → ℤ → E}

def segmentSize (V : Ω → ℤ → E) (ω : Ω) (i : ℤ) := ‖V ω i‖+‖V ω (i+1)‖

namespace LocalHorizontal

variable (hV : LocalHorizontal F μ V) (hs : F.Stationary μ)
  (hnorm : ∀ᵐ ω ∂μ, V ω 0=0 ∧ V ω 1=1)

include hV hs hnorm

theorem reciprocal (i : ℤ) : ∀ᵐ ω ∂μ,
    ‖V ω (i+1)-V ω i‖ *
      ‖V (F.space.move i ω) (-i+1)-V (F.space.move i ω) (-i)‖ = 1 := by
  filter_upwards [hV.shift 0 i,hnorm,(hs.space i).quasiMeasurePreserving.ae hnorm]
    with ω hw h₀ h₁
  obtain ⟨a,b,_,he⟩ := hw
  simp only [Flow.root,F.time.zero,F.relabel_apply,F.initial] at he
  have hu := he i
  have hv := he (i+1)
  rw [sub_self,h₁.1] at hu
  rw [add_sub_cancel_left,h₁.2] at hv
  have hm : a * (V ω (i+1)-V ω i) = 1 := by
    rw [mul_sub,← add_sub_add_right_eq_sub _ _ b,← hu,← hv,sub_zero]
  have hp : V (F.space.move i ω) (-i+1)-V (F.space.move i ω) (-i) = a := by
    rw [show -i+1 = 1-i by omega,← zero_sub,he,he,h₀.1,h₀.2,
      mul_zero,mul_one,zero_add,add_sub_cancel_right]
  rw [hp,mul_comm,← norm_mul,hm,norm_one]

variable [BorelSpace E] [IsFiniteMeasure μ]

theorem segment_bound {R : ℝ} (hR : 0 < R) (i : ℤ) :
    μ.real {ω | ¬ (‖V ω i‖ ≤ R ∧ ‖V ω (i+1)‖ ≤ R ∧
      1/R ≤ ‖V ω (i+1)-V ω i‖)} ≤
    μ.real {ω | R < segmentSize V ω i} + μ.real {ω | R < segmentSize V ω (-i)} := by
  let A (k : ℤ) := {ω | R < segmentSize V ω k}
  have hm (k : ℤ) : MeasurableSet (A k) :=
    measurableSet_lt measurable_const ((hV.measurable k).norm.add (hV.measurable (k+1)).norm)
  have he := (hs.space i).measureReal_preimage (hm (-i)).nullMeasurableSet
  refine le_trans ?_ ((measureReal_union_le (μ:=μ) (A i) (F.space.move i ⁻¹' A (-i))).trans_eq
    (congrArg (μ.real (A i) + ·) he))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hV.reciprocal hs hnorm i] with ω hw
  intro hx
  by_contra hn
  obtain ⟨h₀,h₁⟩ := not_or.mp hn
  have ha : segmentSize V ω i ≤ R := le_of_not_gt h₀
  have hb : segmentSize V (F.space.move i ω) (-i) ≤ R := le_of_not_gt h₁
  refine hx ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans ha,
    (le_add_of_nonneg_left (norm_nonneg _)).trans ha,(div_le_iff₀ hR).mpr ?_⟩
  rw [← hw]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ((add_comm _ _).le.trans hb))
    (norm_nonneg _)

theorem space_tails (htail : ∀ᵐ ω ∂μ, AxisTail (fun i => ‖V ω i‖)) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop,
      axisMean 1 n (fun i => μ.real {ω | ¬ (‖V ω i‖ ≤ R ∧ ‖V ω (i+1)‖ ≤ R ∧
        1/R ≤ ‖V ω (i+1)-V ω i‖)}) < ε := by
  have hm (i : ℤ) : Measurable (fun ω => segmentSize V ω i) :=
    (hV.measurable i).norm.add (hV.measurable (i+1)).norm
  have ht : ∀ᵐ ω ∂μ, AxisTail (segmentSize V ω) :=
    htail.mono fun _ h => h.plus (h.shifted 1)
  obtain ⟨R,hR,hr⟩ := axisTail_mean hm ht (ε/2) (half_pos hε)
  refine ⟨R,hR,?_⟩
  filter_upwards [hr] with n hn
  apply lt_of_le_of_lt (axisMean_mono (hV.segment_bound hs hnorm hR) 1 n)
  let f := fun i => μ.real {ω | R < segmentSize V ω i}
  have he : axisMean 1 n (fun i => f i + f (-i)) =
      axisMean 1 n f + axisMean 1 n (fun i => f (-i)) := by
    rw [axisMean,axisMean,axisMean,sum_add_distrib,add_div]
  rw [he,axisMean_neg]
  exact (add_lt_add hn hn).trans_eq (add_halves ε)

end LocalHorizontal
end Directions.BandGap.Lift
