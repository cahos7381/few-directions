/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.DriftAverage
/-!
# The spatial mean of the particle speeds vanishes

The signed step at the root is a spatial coboundary. The absence of a
simultaneous global translation is the only extra geometric hypothesis.
-/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory Function
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank.Flow

open Average
variable {Ω : Type*} {F : Flow Ω} {ω : Ω}

def Balanced (F : Flow Ω) (ω : Ω) : Prop :=
  F.rank ω 1 0 ≠ 0 → F.Swap ω 0 0 1 ∨ F.Swap ω 0 (-1) 0

def rightward (F : Flow Ω) (ω : Ω) : ℝ := if F.Site ω then 1 else 0

theorem rightward_bound (F : Flow Ω) (ω : Ω) : |F.rightward ω| ≤ 1 := by
  unfold rightward
  split <;> norm_num

theorem Balanced.step (h : F.Balanced ω) :
    F.stepSize ω = F.rightward ω - F.rightward (F.space.neg ω) := by
  have hi := abs_le.mp (F.local_step ω 0)
  have hl := abs_le.mp (F.local_step ω (-1))
  have hr := abs_le.mp (F.local_step ω 1)
  simp only [Balanced,Swap,Flip,F.initial,zero_add] at h
  simp only [stepSize,rightward,Site,Axis.neg,F.spatial,add_neg_cancel,zero_add,
    sub_lt_sub_iff_right]
  by_cases ha : F.rank ω 1 1 < F.rank ω 1 0 <;>
    by_cases hb : F.rank ω 1 0 < F.rank ω 1 (-1) <;>
    norm_num [ha,hb] <;> try omega
  exact_mod_cast (show F.rank ω 1 0 = -1 by omega)

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem restrict_ae {T : Ω → Ω} {A : Set Ω} (hT : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) (he : ∀ᵐ ω ∂μ, T ω ∈ A ↔ ω ∈ A) :
    MeasurePreserving T (μ.restrict A) (μ.restrict A) := by
  have hh : T ⁻¹' A =ᵐ[μ] A := he
  simpa only [Measure.restrict_congr_set hh] using hT.restrict_preimage hA

namespace Stationary

variable [IsFiniteMeasure μ]

theorem step_integral (h : F.Stationary μ) (hb : ∀ᵐ ω ∂μ, F.Balanced ω)
    {A : Set Ω} (hA : MeasurableSet A) (ha : ∀ ω, F.space.neg ω ∈ A ↔ ω ∈ A) :
    (∫ ω in A, F.stepSize ω ∂μ) = 0 := by
  have hr : Measurable F.rightward :=
    Measurable.ite h.measurable_site measurable_const measurable_const
  have ht := restrict_invariant (h.space (-1)) hA ha
  have hi := integrable_of_bound (μ:=μ.restrict A) hr F.rightward_bound
  have hj := integrable_of_bound (μ:=μ.restrict A) (hr.comp ht.measurable)
    (fun x => F.rightward_bound (F.space.neg x))
  apply (integral_congr_ae (ae_restrict_of_ae (hb.mono fun _ hw => hw.step))).trans
  change Integrable (fun x => F.rightward (F.space.neg x)) _ at hj
  rw [integral_sub hi hj,integral_pull (T:=F.space.neg) ht hr,sub_self]

theorem mean_sign (h : F.Stationary μ) (hb : ∀ᵐ ω ∂μ, F.Balanced ω) (s : ℝ) :
    ∀ᵐ ω ∂μ, s*F.spatialMean ω ≤ 0 := by
  let A := {ω | 0 ≤ s*F.spatialMean ω}
  have hm : MeasurableSet A := measurableSet_le measurable_const
    (measurable_const.mul h.measurable_mean)
  have hs (j : ℤ) (ω : Ω) : F.space.move j ω ∈ A ↔ ω ∈ A := by
    simp only [A,Set.mem_ofPred_eq,F.mean_fixed]
  have he : ∀ᵐ ω ∂μ, F.follow.pos ω ∈ A ↔ ω ∈ A := by
    filter_upwards [h.mean_preserved] with ω hω
    simp only [A,Set.mem_ofPred_eq,hω]
  have hf := restrict_ae (h.follow 1) hm he
  have hh : (∫ ω in A, F.spatialMean ω ∂μ) = 0 := by
    rw [h.mean_integral hm (hs 1)]
    have hd : F.drift = upper F.follow.pos F.stepSize := by
      funext x
      rw [drift,speed,F.space.zero]
    rw [hd,integral_upper_eq hf h.measurable_step F.stepSize_bound]
    exact h.step_integral hb hm (hs (-1))
  have hi := (integrable_of_bound (μ:=μ.restrict A) h.measurable_mean F.mean_bound).const_mul s
  have hp : (0 : Ω → ℝ) ≤ᵐ[μ.restrict A] (fun ω => s*F.spatialMean ω) := ae_restrict_mem hm
  have hz := (integral_eq_zero_iff_of_nonneg_ae hp hi).mp (by rw [integral_const_mul,hh,mul_zero])
  filter_upwards [(ae_restrict_iff' hm).mp hz] with ω hw
  exact le_of_not_gt fun he => he.ne (hw he.le).symm

theorem centered (h : F.Stationary μ) (hb : ∀ᵐ ω ∂μ, F.Balanced ω) :
    ∀ᵐ ω ∂μ, F.spatialMean ω = 0 := by
  filter_upwards [h.mean_sign hb 1,h.mean_sign hb (-1)] with ω hp hn
  linarith

theorem mean_zero (h : F.Stationary μ) (hb : ∀ᵐ ω ∂μ, F.Balanced ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (∑ i ∈ range n, -F.speed ω i)/(n:ℝ)) atTop (𝓝 0) := by
  have he := pointwise (h.space 1) (show Measurable F.drift from h.measurable_speed 0)
    F.drift_bound
  filter_upwards [h.centered hb,he] with ω hz ht
  change Tendsto _ _ (𝓝 (F.spatialMean ω)) at ht
  rw [hz] at ht
  simpa only [birkhoffAverage,birkhoffSum,smul_eq_mul,← F.space.nat_move,drift,
    F.speed_spatial,zero_add,sum_neg_distrib,neg_div,div_eq_inv_mul,mul_neg,neg_zero]
    using ht.neg

end Stationary
end Directions.BandGap.Lift.Rank.Flow
