/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.FlowSpeed

/-!
# Almost sure two-sided rank velocities
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Topology Function Average
variable {Ω : Type*}

namespace Flow

variable (P : Flow Ω)

theorem integer_limit {Y : Type*} [TopologicalSpace Y] {u : ℤ → Y} {y : Y}
    (hp : Tendsto (fun n : ℕ => u n) atTop (𝓝 y))
    (hm : Tendsto (fun n : ℕ => u (-(n:ℤ))) atTop (𝓝 y)) :
    Tendsto u cofinite (𝓝 y) := by
  rw [Int.cofinite_eq, tendsto_sup]
  constructor
  · intro s hs
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hm hs)
    change ∀ᶠ n in atBot, u n ∈ s
    filter_upwards [eventually_le_atBot (-(N:ℤ))] with n hn
    have he : -((-n).toNat:ℤ) = n := by omega
    simpa only [Set.mem_preimage, he] using hN (-n).toNat (by omega)
  · intro s hs
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hp hs)
    change ∀ᶠ n in atTop, u n ∈ s
    filter_upwards [eventually_ge_atTop (N:ℤ)] with n hn
    have he : (n.toNat:ℤ) = n := by omega
    simpa only [Set.mem_preimage, he] using hN n.toNat (by omega)

theorem constant_drift (i : ℤ) : Drift (fun _ => i) 0 := by
  unfold Drift
  have h := tendsto_one_div_atTop_nhds_zero_nat.const_mul (i:ℝ)
  rw [mul_zero] at h
  apply integer_limit
  · simpa only [← mul_div_assoc, mul_one, Int.cast_natCast] using h
  · simpa only [← mul_div_assoc, mul_one, Int.cast_neg, Int.cast_natCast, div_neg, neg_zero]
      using h.neg

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {P}

theorem Stationary.origin_drift (h : P.Stationary μ) :
    ∀ᵐ ω ∂μ, Drift (fun j => P.rank ω j 0) (P.speed ω 0) := by
  have hh := h.follow
  have hp := pointwise (hh 1) h.measurable_step P.stepSize_bound
  have hm := reverse (hh 1) (hh (-1)) P.follow.inverse P.follow.inverse'
    h.measurable_step P.stepSize_bound
  filter_upwards [hp, (hh (-1)).quasiMeasurePreserving.ae hm] with ω hf hb
  have he := upper_invariant P.stepSize_bound P.follow.pos (P.follow.neg ω)
  rw [P.follow.inverse' ω] at he
  rw [speed, P.space.zero, Drift]
  apply integer_limit
  · simpa only [P.forward_avg, Int.cast_natCast, Axis.pos] using hf
  · rw [he]
    simpa only [P.reverse_avg, Int.cast_neg, Int.cast_natCast, Axis.pos, Axis.neg] using hb

theorem Stationary.drifts (h : P.Stationary μ) :
    ∀ᵐ ω ∂μ, ∀ i, Drift (fun j => P.rank ω j i) (P.speed ω i) := by
  filter_upwards [ae_all_iff.mpr (fun i => (h.space i).quasiMeasurePreserving.ae
    h.origin_drift)] with ω hω
  intro i
  have hv := hω i
  simp only [P.spatial, P.speed_spatial, zero_add] at hv
  have he := hv.sub (constant_drift (-i))
  simpa only [sub_zero, sub_neg_eq_add, sub_add_cancel] using he

end Flow

end Directions.BandGap.Lift.Rank
