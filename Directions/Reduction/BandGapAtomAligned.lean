module

public import Directions.Reduction.BandGapAtomSites

/-!
# Distinct sites on a line give strictly separated projected clusters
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

variable {P V S : Finset ℂ} {x y z u d : ℂ} {r δ : ℝ}

/-- For a projected coordinate, center separation exceeds four times the cluster radius. -/
theorem along_centers (hs : Spaced V r) (hx : x ∈ V) (hy : y ∈ V) (hne : x ≠ y)
    (hu : ‖u‖ = 1) (hc : code (x-y) = code u)
    (h : along u x ≤ along u y) : 4*r < along u y - along u x := by
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hh := (code_eq_iff_det hu' (sub_ne_zero.mpr hne)).mp hc.symm
  rw [det_diff] at hh
  have hp := pythagorean hu x y
  rw [hh, zero_pow (by decide : 2 ≠ 0), zero_add, ← neg_sub (along u y) (along u x), neg_sq] at hp
  have he : along u y - along u x = ‖x-y‖ :=
    (sq_eq_sq₀ (sub_nonneg.mpr h) (norm_nonneg _)).mp hp
  rw [he, ← dist_eq_norm]
  exact hs _ hx _ hy hne

theorem along_parcel {a : ℂ} (hu : ‖u‖ = 1) (ha : a ∈ parcel P r x) :
    |along u x - along u a| < r := by
  have h := (mem_filter.mp ha).2
  rw [dist_eq_norm] at h
  rw [along, ← det_diff]
  exact (det_bound (along_norm hu) (x-a)).trans_lt h

theorem along_split (hs : Spaced V r) (hx : x ∈ V) (hy : y ∈ V) (hne : x ≠ y)
    (hu : ‖u‖ = 1) (hc : code (x-y) = code u)
    (h : along u x ≤ along u y) {a b : ℂ}
    (ha : a ∈ parcel P r x) (hb : b ∈ parcel P r y) : along u a < along u b := by
  have h₁ := abs_lt.mp (along_parcel hu ha)
  have h₂ := abs_lt.mp (along_parcel hu hb)
  have hp := along_centers hs hx hy hne hu hc h
  linarith

end BandGap

end Directions
