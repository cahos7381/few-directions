/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.FlowNarrow

/-!
# Equal-speed particles never cross in a stationary simple flow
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

theorem narrow_of_equal {ω : Ω} (hs : P.Site ω)
    (hd : ∀ i, Drift (fun j => P.rank ω j i) (P.speed ω i))
    (he : P.speed ω 1 = P.speed ω 0) (q : ℕ) :
    ω ∈ ⋃ M, P.narrow q M := by
  have hl := (hd 1).sub (hd 0)
  rw [he, sub_self, Drift] at hl
  have hneg : Tendsto (fun n : ℕ => -(n:ℤ)) atTop cofinite :=
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).mono_right atBot_le_cofinite
  have ht := ((hl.comp hneg).abs.const_mul (q:ℝ))
  rw [abs_zero, mul_zero] at ht
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    ((ht.eventually (gt_mem_nhds zero_lt_one)).and (eventually_gt_atTop 0))
  refine Set.mem_iUnion.mpr ⟨M, (P.narrow_iff q M ω).mpr ⟨hs, ?_⟩⟩
  intro n hn
  obtain ⟨h,hpos⟩ := hM n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hpos
  simp only [Function.comp_apply, abs_div, Int.cast_neg, Int.cast_natCast, abs_neg,
    abs_of_pos hp, ← mul_div_assoc, div_lt_iff₀ hp, one_mul] at h
  have hi : (q:ℤ) * |P.rank ω (-(n:ℤ)) 1 - P.rank ω (-(n:ℤ)) 0| ≤ (n:ℤ) := by
    exact_mod_cast h.le
  rw [← Int.natCast_natAbs] at hi
  exact_mod_cast hi

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {P}

theorem Stationary.root_separated (h : P.Stationary μ) (hs : ∀ᵐ ω ∂μ, P.Single ω) :
    ∀ᵐ ω ∂μ, P.Site ω → P.speed ω 1 ≠ P.speed ω 0 := by
  let A := ⋂ q : ℕ, ⋃ M, P.narrow q M
  have ha : μ A = 0 := by
    refine null_of_intensity (D := 3 * μ.real Set.univ) fun q hq => ?_
    have ht := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iUnion_atTop (μ := μ) (P.narrow_mono q))
    have he : A ⊆ ⋃ M, P.narrow q M := Set.iInter_subset (fun q => ⋃ M, P.narrow q M) q
    refine (mul_le_mul_of_nonneg_left (measureReal_mono he) (by positivity : 0 ≤ (q:ℝ))).trans ?_
    exact le_of_tendsto (ht.const_mul (q:ℝ))
      (Eventually.of_forall fun M => h.narrow_bound hs hq M)
  filter_upwards [h.drifts, measure_eq_zero_iff_ae_notMem.mp ha] with ω hd hh
  exact fun hw he => hh (Set.mem_iInter.mpr (P.narrow_of_equal hw hd he))

theorem Stationary.separated (h : P.Stationary μ) (hs : ∀ᵐ ω ∂μ, P.Single ω) :
    ∀ᵐ ω ∂μ, ∀ t i k, P.Swap ω t i k → P.speed ω i ≠ P.speed ω k := by
  have he (t a : ℤ) := (h.root t a).quasiMeasurePreserving.ae (h.root_separated hs)
  filter_upwards [ae_all_iff.mpr (fun t => ae_all_iff.mpr (he t))] with ω hω
  intro t i k hk
  have hl {i k : ℤ} (hs' : P.Swap ω t i k) (hlt : P.rank ω t i < P.rank ω t k) :
      P.speed ω i ≠ P.speed ω k := by
    have hi := P.speed_root ω t (P.rank ω t i) i
    have hj := P.speed_root ω t (P.rank ω t i) k
    rw [sub_self] at hi
    rw [(P.swap_left hs' hlt).1, add_sub_cancel_left] at hj
    rw [← hi, ← hj]
    exact (hω t _ (P.site_of_left hs' hlt)).symm
  rcases lt_or_gt_of_ne ((P.bij ω t).1.ne (P.swap_ne hk)) with ht|ht
  · exact hl hk ht
  exact (hl (P.swap_symm hk) ht).symm

end Flow

end Directions.BandGap.Lift.Rank
