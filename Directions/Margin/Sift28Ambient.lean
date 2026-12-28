module

public import Directions.Margin.Sift28Atoms

/-!
# Compact ambient limit and the fixed-ratio normalization
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

open MeasureTheory Filter Wiring Wiring.Sectors
open scoped Topology ENNReal

variable {μ : Measure ℂ} {P : ℕ → Finset ℂ} {B : ℝ}

theorem bounded_subsequence (hp : ∀ i, (P i).Nonempty)
    (hb : ∀ i, ∀ p ∈ P i, ‖p‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (μ : Measure ℂ), StrictMono φ ∧ IsProbabilityMeasure μ ∧
      EmpiricalLimit (P ∘ φ) μ := by
  apply empirical_subsequence hp (isCompact_closedBall (0:ℂ) B)
  intro i z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hb i z hz

theorem bounded_limit [IsProbabilityMeasure μ] (hl : EmpiricalLimit P μ)
    (hp : ∀ i, (P i).Nonempty) (hb : ∀ i, ∀ p ∈ P i, ‖p‖ ≤ B) :
    ∀ᵐ z ∂μ, ‖z‖ ≤ B := by
  refine (live_ae μ).mono fun z hz => ?_
  by_contra! h
  let r := min 1 (‖z‖ - B)
  have hr : 0 < r := lt_min zero_lt_one (sub_pos.mpr h)
  have hs : ∀ p ∈ ({z} : Finset ℂ), p ∈ live μ := by simpa using hz
  obtain ⟨i,hi⟩ := (parcel_eventually hl hp hs hr (min_le_left _ _)).exists
  obtain ⟨p,hp'⟩ := (hi z (mem_singleton_self _)).1
  obtain ⟨hp'',hd⟩ := mem_filter.mp hp'
  rw [dist_eq_norm] at hd
  linarith [hb i _ hp'', hd.trans_le (min_le_right _ _), norm_sub_norm_le z p]

theorem diameter_bound (hb : ∀ i, ∀ p ∈ P i, ‖p‖ ≤ 512) :
    ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ 1024 := by
  intro i p hp z hz
  linarith [norm_sub_le p z, hb i p hp, hb i z hz]

theorem ratio_eight_fifths {S : Finset ℂ}
    (hm : ((lines S).card : ℝ) ≤ 1.502 * S.card) :
    ((lines S).card : ℝ) ≤ 8/5 * S.card := by
  linarith [Nat.cast_nonneg (α := ℝ) S.card]

/-- The common source of either output, before any vertices are discarded. -/
structure Ambient (P : ℕ → Finset ℂ) (μ : Measure ℂ) : Prop where
  size : Tendsto (fun i => (P i).card) atTop atTop
  nonempty : ∀ i, (P i).Nonempty
  regular : ∀ i, Regular (P i)
  isotropic : ∀ i, Isotropic (P i)
  bounded : ∀ i, ∀ p ∈ P i, ‖p‖ ≤ 512
  ratio : ∀ i, ((lines (P i)).card : ℝ) ≤ 1.502 * (P i).card
  nochief : ∀ i, ¬ Chief (P i) 2
  probability : IsProbabilityMeasure μ
  limit : EmpiricalLimit P μ
  diffuse : NullSingletonClass μ
  graph : NoReconstruction μ
  line : ∀ p d, μ (rayLine p d) = 0

end Directions.BandGap.Sift
