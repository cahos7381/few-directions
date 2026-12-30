/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.FlowSwap

/-!
# The spatial mean of the drift is invariant along a particle

The preimage of a spatially invariant event under the tagged trajectory
equals its preimage under the time shift. It is again spatially invariant.
Testing the Birkhoff limit against such events avoids any boundary errors.
-/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory Function
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank.Flow

open Average

variable {Ω : Type*}

def drift (F : Flow Ω) (ω : Ω) := F.speed ω 0

def spatialMean (F : Flow Ω) := upper F.space.pos F.drift

variable (F : Flow Ω)

theorem drift_bound (ω : Ω) : |F.drift ω| ≤ 1 := F.speed_bound ω 0

theorem mean_bound (ω : Ω) : |F.spatialMean ω| ≤ 1 := abs_upper_le F.drift_bound _ _

theorem drift_fixed (t : ℤ) (ω : Ω) : F.drift (F.follow.move t ω) = F.drift ω := by
  simpa only [drift,follow,sub_self] using F.speed_root ω t (F.rank ω t 0) 0

theorem mean_fixed (j : ℤ) (ω : Ω) : F.spatialMean (F.space.move j ω) = F.spatialMean ω :=
  Axis.move_fixed (U:=F.space) F.spatialMean (upper_invariant F.drift_bound _) j ω

theorem mean_follow (t : ℤ) (ω : Ω) :
    F.spatialMean (F.follow.move t ω) = F.spatialMean (F.time.move t ω) :=
  F.mean_fixed _ _

theorem mean_follow_space (t j : ℤ) (ω : Ω) :
    F.spatialMean (F.follow.move t (F.space.move j ω)) = F.spatialMean (F.follow.move t ω) := by
  rw [F.mean_follow,F.mean_follow,F.comm t j,F.mean_fixed]

variable [MeasurableSpace Ω] {μ : Measure Ω} {F}

theorem integral_pull {T : Ω → Ω} {g : Ω → ℝ} {ν : Measure Ω}
    (hT : MeasurePreserving T μ ν) (hg : Measurable g) :
    (∫ ω, g (T ω) ∂μ) = ∫ ω, g ω ∂ν := by
  rw [← hT.map_eq]
  exact (integral_map hT.measurable.aemeasurable hg.aestronglyMeasurable).symm

theorem ae_le_of_fixed_integrals {T : Ω → Ω} {g f : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hi : Integrable f μ) (hj : Integrable g μ)
    (hf' : ∀ ω, f (T ω) = f ω) (hg' : ∀ ω, g (T ω) = g ω)
    (he : ∀ A : Set Ω, MeasurableSet A → (∀ ω, T ω ∈ A ↔ ω ∈ A) →
      (∫ ω in A, f ω ∂μ) = ∫ ω in A, g ω ∂μ) :
    f ≤ᵐ[μ] g := by
  let A := {ω | g ω ≤ f ω}
  have hm : MeasurableSet A := measurableSet_le hg hf
  have hA := he A hm (fun ω => by simp only [A,Set.mem_ofPred_eq,hf',hg'])
  have hnn : (0 : Ω → ℝ) ≤ᵐ[μ.restrict A] f - g := by
    filter_upwards [ae_restrict_mem hm] with ω hw
    exact sub_nonneg.mpr hw
  have hz : f - g =ᵐ[μ.restrict A] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae hnn (hi.restrict.sub hj.restrict)).mp
    simp only [Pi.sub_apply,integral_sub hi.restrict hj.restrict,hA,sub_self]
  filter_upwards [(ae_restrict_iff' hm).mp hz] with ω hw
  rcases le_total (f ω) (g ω) with h|h
  · exact h
  exact (sub_eq_zero.mp (hw h)).le

theorem ae_eq_of_fixed_integrals {T : Ω → Ω} {g f : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hi : Integrable f μ) (hj : Integrable g μ)
    (hf' : ∀ ω, f (T ω) = f ω) (hg' : ∀ ω, g (T ω) = g ω)
    (he : ∀ A : Set Ω, MeasurableSet A → (∀ ω, T ω ∈ A ↔ ω ∈ A) →
      (∫ ω in A, f ω ∂μ) = ∫ ω in A, g ω ∂μ) :
    f =ᵐ[μ] g := by
  filter_upwards [ae_le_of_fixed_integrals hf hg hi hj hf' hg' he,
    ae_le_of_fixed_integrals hg hf hj hi hg' hf' (fun A h₁ h₂ => (he A h₁ h₂).symm)]
    with ω hl hr
  exact le_antisymm hl hr

namespace Stationary

theorem measurable_mean (h : F.Stationary μ) : Measurable F.spatialMean :=
  measurable_upper (h.space 1).measurable (h.measurable_speed 0)

variable [IsFiniteMeasure μ]

theorem mean_integral (h : F.Stationary μ) {A : Set Ω} (hA : MeasurableSet A)
    (ha : ∀ ω, F.space.pos ω ∈ A ↔ ω ∈ A) :
    (∫ ω in A, F.spatialMean ω ∂μ) = ∫ ω in A, F.drift ω ∂μ :=
  integral_upper_eq (restrict_invariant (h.space 1) hA ha) (h.measurable_speed 0) F.drift_bound

theorem mean_preserved (h : F.Stationary μ) :
    ∀ᵐ ω ∂μ, F.spatialMean (F.follow.pos ω) = F.spatialMean ω := by
  have hm := h.measurable_mean
  have ht := (h.follow (-1)).measurable
  have hf := hm.comp (h.follow 1).measurable
  have hi := integrable_of_bound (μ:=μ) hf (fun x => F.mean_bound (F.follow.pos x))
  refine ae_eq_of_fixed_integrals hf hm hi (integrable_of_bound hm F.mean_bound)
    (F.mean_follow_space 1 1) (F.mean_fixed 1) ?_
  intro A hA ha
  let S := F.follow.neg ⁻¹' A
  have hs : MeasurableSet S := ht hA
  have hs' : ∀ ω, F.space.pos ω ∈ S ↔ ω ∈ S := by
    have hall : ∀ j ω, F.space.move j ω ∈ A ↔ ω ∈ A := by
      intro j ω
      exact Iff.of_eq (Axis.move_fixed (U:=F.space) (fun x => x ∈ A)
        (fun x => propext (ha x)) j ω)
    have he (x : Ω) : x ∈ S ↔ F.time.neg x ∈ A := hall _ _
    intro ω
    rw [he,he,Axis.pos,Axis.neg,F.comm (-1) 1,hall]
  have hr := (h.follow (-1)).restrict_preimage hA
  have hx := integral_pull hr hf
  have hy := integral_pull hr (show Measurable F.drift from h.measurable_speed 0)
  simp only [comp_apply,show ∀ x, F.follow.move 1 (F.follow.move (-1) x) = x from
    F.follow.inverse',F.drift_fixed] at hx hy
  exact hx.symm.trans ((h.mean_integral hs hs').trans
    (hy.trans (h.mean_integral hA ha).symm))

end Stationary
end Directions.BandGap.Lift.Rank.Flow
