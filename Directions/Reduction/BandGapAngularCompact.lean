module

public import Directions.Reduction.BandGapAngularBase

/-!
# Weak limits of ordinary uniform direction probabilities on the unit circle
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

open Wiring Wiring.Sectors

variable {Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {C α : ℝ}
variable {P : Finset ℂ} {p q d : ℂ} {f : ℂ → ℝ} {φ : ℕ → ℕ}

theorem code_radius (h : d ∈ codes P) : ‖d‖ = 1 := by
  obtain ⟨x,_,y,_,hne,rfl⟩ := mem_codes.mp h
  exact code_norm (sub_ne_zero.mpr hne)

theorem code_nonempty (h : 1 < P.card) : (codes P).Nonempty := by
  obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp h
  exact ⟨_, code_sub_mem hp hq hne⟩

theorem code_support [IsProbabilityMeasure μ] (hp : ∀ i, (codes (Q i)).Nonempty)
    (hl : EmpiricalLimit (fun i => codes (Q i)) μ) :
    ∀ᵐ d ∂μ, ‖d‖ = 1 := by
  filter_upwards [live_ae μ] with d hd
  by_contra h
  let r := min 1 |‖d‖ - 1|
  have hr : 0 < r := lt_min zero_lt_one (abs_pos.mpr (sub_ne_zero.mpr h))
  have hs : ∀ p ∈ ({d} : Finset ℂ), p ∈ live μ := by simpa using hd
  obtain ⟨i,hi⟩ := (parcel_eventually hl hp hs hr (min_le_left _ _)).exists
  obtain ⟨p,hp⟩ := (hi d (mem_singleton_self _)).1
  obtain ⟨hp',hd'⟩ := mem_filter.mp hp
  have he := abs_norm_sub_norm_le d p
  rw [code_radius hp'] at he
  rw [dist_eq_norm] at hd'
  exact (hd'.trans_le (min_le_right _ _)).not_ge he

theorem extract_codes (hp : ∀ i, (codes (Q i)).Nonempty) :
    ∃ (φ : ℕ → ℕ) (μ : Measure ℂ), StrictMono φ ∧ IsProbabilityMeasure μ ∧
      EmpiricalLimit (fun i => codes (Q (φ i))) μ := by
  apply empirical_subsequence hp (isCompact_closedBall (0:ℂ) 1)
  intro i d hd
  rw [Metric.mem_closedBall, dist_zero_right, code_radius hd]

end BandGap

end Directions
