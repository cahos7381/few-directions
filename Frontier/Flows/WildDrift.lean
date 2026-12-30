/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildSpeed
public import Lift30.Flows.FlowDrift

/-!
# Two-sided rank velocities with a finite first moment
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {Ω : Type*}

namespace Flow

variable (P : Flow Ω)

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {P}

theorem Stationary.origin_drift (h : P.Stationary μ) (hi : Integrable P.stepSize μ) :
    ∀ᵐ ω ∂μ, Drift (fun j => P.rank ω j 0) (P.speed ω 0) := by
  have hh := h.follow
  have hp := Truncation.averages (hh 1) h.measurable_step hi
  have hm := Truncation.backwards (hh 1) (hh (-1)) P.follow.inverse P.follow.inverse'
    h.measurable_step hi
  filter_upwards [hp, (hh (-1)).quasiMeasurePreserving.ae hm] with ω hf hb
  have he := Truncation.fixed P.follow.pos P.stepSize (P.follow.neg ω)
  rw [P.follow.inverse' ω] at he
  rw [speed, P.space.zero, Drift]
  apply Rank.Flow.integer_limit
  · simpa only [P.forward_avg, Int.cast_natCast, Axis.pos] using hf
  · rw [he]
    simpa only [P.reverse_avg, Int.cast_neg, Int.cast_natCast, Axis.pos, Axis.neg] using hb

theorem Stationary.drifts (h : P.Stationary μ) (hi : Integrable P.stepSize μ) :
    ∀ᵐ ω ∂μ, ∀ i, Drift (fun j => P.rank ω j i) (P.speed ω i) := by
  filter_upwards [ae_all_iff.mpr (fun i => (h.space i).quasiMeasurePreserving.ae
    (h.origin_drift hi))] with ω hω
  intro i
  have hv := hω i
  simp only [P.spatial, P.speed_spatial, zero_add] at hv
  have he := hv.sub (Rank.Flow.constant_drift (-i))
  simpa only [sub_zero, sub_neg_eq_add, sub_add_cancel] using he

end Flow

end Directions.BandGap.Lift.Rank.Wild
