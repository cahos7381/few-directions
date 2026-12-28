module

public import Directions.Reduction.BandGapRadiusBound

/-!
# Endpoint power control without an a priori diameter bound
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

theorem eventual_radius (hn : ∀ i, Isotropic (P i))
    (hg : ∀ i, General (P i))
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) :
    ∀ᶠ i in atTop, ∀ z ∈ P i, ‖z‖ ≤ 512 := by
  filter_upwards [hm (1/10) (by norm_num)] with i hi
  apply radius_bound (hg i) (hn i)
  linarith

theorem sequence_diameter (hn : ∀ i, Isotropic (P i))
    (hg : ∀ i, General (P i))
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) :
    ∃ R : ℝ, ∀ i, ∀ p ∈ P i, ∀ q ∈ P i, ‖p-q‖ ≤ R := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventual_radius hn hg hm)
  let V := (Finset.range N).biUnion P
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℂ)).mp V.finite_toSet.isBounded
  have h (i) (p) (hp : p ∈ P i) : ‖p‖ ≤ max 512 r := by
    by_cases hi : N ≤ i
    · exact (hN i hi p hp).trans (le_max_left _ _)
    have hv : p ∈ V := mem_biUnion.mpr ⟨i, mem_range.mpr (lt_of_not_ge hi), hp⟩
    have hh := Metric.mem_closedBall.mp (hr hv)
    rw [dist_zero_right] at hh
    exact hh.trans (le_max_right _ _)
  exact ⟨max 512 r + max 512 r, fun i p hp q hq => norm_sub_le_of_le (h i p hp) (h i q hq)⟩

theorem radius_control (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hg : ∀ i, Regular (P i)) (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hc : ∀ i, ¬ Chief (P i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) :
    NullSingletonClass μ ∧ NoReconstruction μ ∧ (∀ p d, μ (rayLine p d) = 0) ∧
      ∀ᵐ p ∂μ, p ∈ live μ ∧ TwoLimits (live μ) p := by
  obtain ⟨R,hR⟩ := sequence_diameter hn (fun i => (hg i).gen) hm
  exact atom_control hl hp hn hR hg hsize hc hm

theorem radius_power (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hg : ∀ i, Regular (P i)) (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hc : ∀ i, ¬ Chief (P i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ᶠ i in atTop, ∀ z : ℂ, ∀ r : ℝ, 0 ≤ r →
      (((P i).filter (fun p => ‖p-z‖ ≤ r)).card:ℝ) ≤
        max 1 (C * (P i).card * r^α) := by
  obtain ⟨R,hR⟩ := sequence_diameter hn (fun i => (hg i).gen) hm
  exact atom_power hl hp hn hR hg hsize hc hm

end BandGap

end Directions
