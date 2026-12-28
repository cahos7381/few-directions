module

public import Directions.Reduction.BandGapRadiusFan

/-!
# The central sample is thin across the direction of an outlier
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Wiring Wiring.Sectors

variable {P S X Y T : Finset ℂ} {x y z p q u : ℂ}

/-- A thin transverse core forces a second full family of directions. -/
theorem thin_observer (hg : General P) (hn : Isotropic P) (hp : P.Nonempty)
    (hu : ‖u‖ = 1)
    (hthin : ∀ a ∈ core P, ∀ b ∈ core P, det u b - det u a ≤ 1/2) :
    (core P).card ≤ (codes P \ sectorLabels P u).card := by
  obtain ⟨q,hq⟩ := core_nonempty hn hp
  obtain ⟨z,hz,ht⟩ := transverse_witness hn hp hu q
  have hgap (p) (h : p ∈ core P) : ‖p-z‖ < 100 * |det u p - det u z| := by
    have h₁ := abs_sub_le (det u z) (det u p) (det u q)
    have h₂ : |det u p - det u q| ≤ 1/2 :=
      abs_sub_le_iff.mpr ⟨hthin q hq p h, hthin p h q hq⟩
    rw [abs_sub_comm (det u z) (det u p)] at h₁
    linarith [norm_nonneg z, norm_sub_le p z, (mem_core.mp h).2]
  have hz' : z ∉ core P := by
    intro h
    simpa using hgap z h
  rw [← card_image_of_injOn (hg.fan_injective hz (core_subset P) hz')]
  exact card_le_card (image_subset_iff.mpr fun p h =>
    outside_cone hu (core_subset P h) hz (hgap p h))

end BandGap

end Directions
