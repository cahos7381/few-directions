module

public import Directions.Reduction.BandGapRadiusSequence

/-!
# One common compact set contains every limiting support
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {B : ℝ}

theorem compact_radius (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i)) (hg : ∀ i, General (P i))
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) :
    live μ ⊆ Metric.closedBall (0 : ℂ) 512 := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  let r := min 1 (‖z‖ - 512)
  have hr : 0 < r := lt_min zero_lt_one (sub_pos.mpr h)
  have hs : ∀ p ∈ ({z} : Finset ℂ), p ∈ live μ := by simpa using hz
  obtain ⟨i,hi,hw⟩ := ((parcel_eventually hl hp hs hr (min_le_left _ _)).and
    (eventual_radius hn hg hm)).exists
  obtain ⟨p,hp⟩ := (hi z (mem_singleton_self _)).1
  obtain ⟨hp',hd⟩ := mem_filter.mp hp
  rw [dist_eq_norm] at hd
  linarith [hw _ hp', hd.trans_le (min_le_right _ _), norm_sub_norm_le z p]

end BandGap

end Directions
