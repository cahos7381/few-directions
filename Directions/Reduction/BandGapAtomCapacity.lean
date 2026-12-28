module

public import Directions.Reduction.BandGapAtomAligned

/-!
# Capacity of a collinear family of disjoint clusters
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

/-- In a collinear family of sites, separate the first cluster from the union of
the others. Every cross direction belongs to this one family of sites. -/
theorem parcel_capacity (hg : General P) (hr : 0 < r) (hs : Spaced V r)
    (hm : ∀ z ∈ V, (parcel P r z).Nonempty) :
    Occupancy.capacity V (fun x => (parcel P r x).card)
      (fun d => (Occupancy.spanCodes P V (parcel P r) d).card + 1) := by
  intro d hd S hsub hcard halign
  obtain ⟨u, hu, hud⟩ := unit_of_code hd
  obtain ⟨x, hx, hmin⟩ := exists_min_image S (along u) (card_pos.mp (by omega))
  let W := S.erase x
  have hw : W.Nonempty := by
    apply card_pos.mp
    rw [show W = S.erase x from rfl, card_erase_of_mem hx]
    omega
  let A := parcel P r x
  let D := W.biUnion (parcel P r)
  have hAS := parcel_subset P r x
  have hDS : D ⊆ P := biUnion_subset.mpr fun _ _ => parcel_subset ..
  have hD : D.Nonempty := by
    obtain ⟨y, hy⟩ := hw
    obtain ⟨b, hb⟩ := hm y (hsub (mem_erase.mp hy).2)
    exact ⟨b, mem_biUnion.mpr ⟨y, hy, hb⟩⟩
  have hcd (y : ℂ) (hy : y ∈ W) : code (x-y) = d := by
    obtain ⟨hu', he⟩ := Occupancy.axis_spec hd
    have hxy := (mem_erase.mp hy).1.symm
    exact (Occupancy.collide hu' hxy (halign x hx y (mem_erase.mp hy).2)).trans he
  have hsep (a : ℂ) (ha : a ∈ A) (b : ℂ) (hb : b ∈ D) : along u a < along u b := by
    obtain ⟨y, hy, hb'⟩ := mem_biUnion.mp hb
    obtain ⟨hne, hys⟩ := mem_erase.mp hy
    exact along_split hs (hsub hx) (hsub hys) hne.symm hu ((hcd y hy).trans hud.symm)
      (hmin _ hys) ha hb'
  have hcross : Third.crossCodes A D ⊆ Occupancy.spanCodes P V (parcel P r) d := by
    intro w hw'
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := Third.mem_cross.mp hw'
    obtain ⟨y, hy, hb'⟩ := mem_biUnion.mp hb
    exact mem_filter.mpr ⟨code_sub_mem (hAS ha) (hDS hb) hab, x, hsub hx, y,
      hsub (mem_erase.mp hy).2, (mem_erase.mp hy).1.symm, hcd _ hy,
      Third.mem_cross.mpr ⟨a, ha, b, hb', hab, rfl⟩⟩
  have hbound := Occupancy.bridge_lower hg hAS hDS (hm _ (hsub hx)) hD
    (u := -(I*u)) hsep
  have hsum : ∑ q ∈ S, (parcel P r q).card = A.card + D.card := by
    have hwsub : (↑W : Set ℂ) ⊆ ↑V := fun _ hw' => hsub (mem_erase.mp hw').2
    rw [show D.card = ∑ y ∈ W, (parcel P r y).card from
      card_biUnion ((parcel_disjoint P hs hr).subset hwsub)]
    exact (add_sum_erase _ _ hx).symm
  rw [hsum]
  exact hbound.trans (Nat.add_le_add_right (card_le_card hcross) _)

end BandGap

end Directions
