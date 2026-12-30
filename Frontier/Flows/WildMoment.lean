/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildProbability

/-!
# No loss of trajectories and an integrable speed observable
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
namespace Drawing

variable {B : ℝ}

variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)}

theorem integrable_fare (j : ℤ) (N : ℕ) (ν : ProbabilityMeasure (State B)) :
    Integrable (fare j N) (ν : Measure (State B)) :=
  (continuous_fare j N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem Weak.no_escape (e : Weak h φ ν) (j : ℤ) :
    ∀ᵐ x ∂(ν : Measure (State B)), ∃ k, hit x.1 0 j k := by
  rw [ae_iff]
  let A : Set (State B) := {x | ¬ ∃ k, hit x.1 0 j k}
  refine null_of_intensity (D := |(j:ℝ)| * |B|) fun N _ => ?_
  have hle : (∫ _ in A, (N:ℝ) ∂(ν : Measure (State B))) ≤
      ∫ x in A, fare j N x ∂(ν : Measure (State B)) :=
    setIntegral_mono_on (integrable_const _) (integrable_fare j N ν).integrableOn
      (by
        unfold A
        rw [show {x : State B | ¬∃ k, hit x.1 0 j k} =
            {x | ∃ k, hit x.1 0 j k}ᶜ from rfl,Set.ofPred_exists]
        exact (MeasurableSet.iUnion fun k =>
          ((clopen_hit 0 j k).preimage continuous_fst).1.measurableSet).compl)
      (fun x hx => (fare_escape hx N).ge)
  rw [setIntegral_const,smul_eq_mul,mul_comm] at hle
  exact hle.trans <| (setIntegral_le_integral (integrable_fare j N ν)
    (Eventually.of_forall (nonneg_fare j N))).trans (e.fare_bound j N)

theorem Weak.valid (e : Weak h φ ν) :
    ∀ᵐ x ∂(ν : Measure (State B)), Valid x.1 := by
  refine e.consistent.and ?_
  refine ae_all_iff.mpr fun w => ae_all_iff.mpr fun j => ?_
  filter_upwards [(e.stationary.root w.1 w.2).quasiMeasurePreserving.ae
    (e.no_escape j)] with x hx
  rw [root_eq] at hx
  simpa only [hit,shift,Wild.Paths.translate,Prod.mk.eta,add_zero] using hx

theorem Weak.integrable_step (e : Weak h φ ν) :
    Integrable (system B).stepSize (ν : Measure (State B)) := by
  let μ := (ν : Measure (State B))
  refine ⟨e.stationary.measurable_step.aestronglyMeasurable,?_⟩
  have h₁ : (∫⁻ x, ‖(system B).stepSize x‖ₑ ∂μ) =
      ∫⁻ x, liminf (fun N => ENNReal.ofReal (fare 1 N x)) atTop ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [e.valid] with x hx
    rw [Real.eNorm_eq_ofReal_abs, (ENNReal.tendsto_ofReal (fare_tendsto hx 1)).liminf_eq]
    change ENNReal.ofReal |((0 + disp x.1 (0,0) 1:ℤ):ℝ)| = _
    rw [zero_add]
    rfl
  have h₂ := MeasureTheory.lintegral_liminf_le'
    (μ := μ) (u := atTop) (f := fun (N : ℕ) x => ENNReal.ofReal (fare 1 N x))
    (fun N => (continuous_fare 1 N).measurable.ennreal_ofReal.aemeasurable)
  refine lt_of_le_of_lt (h₁.le.trans h₂) (lt_of_le_of_lt
    (liminf_le_of_frequently_le ?_) (ENNReal.ofReal_lt_top (r := |(1:ℝ)| * |B|)))
  refine Eventually.frequently <| Eventually.of_forall fun N => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_fare 1 N ν)
    (Eventually.of_forall (nonneg_fare _ _))]
  exact ENNReal.ofReal_le_ofReal (by simpa using e.fare_bound 1 N)

end Drawing

end Directions.BandGap.Lift.Rank.Wild
