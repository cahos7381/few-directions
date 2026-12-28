module

public import Directions.Reduction.BandGapAtomScale

/-!
# Separated neighborhoods give disjoint families of empirical directions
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

theorem parcel_subset (P : Finset ℂ) (r : ℝ) (x : ℂ) : parcel P r x ⊆ P :=
  filter_subset _ _

theorem parcel_disjoint (P : Finset ℂ) (hs : Spaced V r) (hr : 0 < r) :
    (↑V : Set ℂ).PairwiseDisjoint (parcel P r) := by
  intro x hx y hy h
  refine disjoint_left.mpr fun z hz hz' => ?_
  have h₁ := (mem_filter.mp hz).2
  have h₂ := (mem_filter.mp hz').2
  linarith [dist_triangle x z y, dist_comm z y, hs x hx y hy h]

theorem parcel_apart (P : Finset ℂ) (hs : Spaced (codes V) δ) (hd : 0 < δ)
    (hf : Faithful V r δ) : Occupancy.apart V (parcel P r) := by
  intro x hx y hy hxy a ha b hb hab hne
  refine disjoint_left.mpr fun u hu hu' => ?_
  obtain ⟨p,hp,q,hq,_,he⟩ := Third.mem_cross.mp hu
  obtain ⟨z,hz,t,ht,_,he'⟩ := Third.mem_cross.mp hu'
  have h₁ := hf x hx y hy hxy p q (mem_filter.mp hp).2 (mem_filter.mp hq).2
  have h₂ := hf a ha b hb hab z t (mem_filter.mp hz).2 (mem_filter.mp ht).2
  rw [he] at h₁
  rw [he', dist_comm] at h₂
  have h₃ := hs _ (code_sub_mem hx hy hxy) _ (code_sub_mem ha hb hab) hne
  linarith [dist_triangle (code (x-y)) u (code (a-b))]

theorem parcel_span (hg : General P) (hs : Spaced V r) (hr : 0 < r)
    (hm : ∀ z ∈ V, (parcel P r z).Nonempty)
    (hx : x ∈ V) (hy : y ∈ V) (hne : x ≠ y) :
    (parcel P r x).card ≤ (Occupancy.spanCodes P V (parcel P r) (code (x-y))).card := by
  obtain ⟨b,hb⟩ := hm y hy
  have hd := parcel_disjoint P hs hr hx hy hne
  have hn : b ∉ parcel P r x := fun h => disjoint_left.mp hd h hb
  have hp := parcel_subset P r y hb
  have hh := hg.fan_injective hp (parcel_subset P r x) hn
  rw [← card_image_of_injOn hh]
  refine card_le_card (image_subset_iff.mpr ?_)
  intro a ha
  have hab : a ≠ b := fun h => hn (h ▸ ha)
  exact mem_filter.mpr ⟨code_sub_mem (parcel_subset _ _ _ ha) hp hab,
    x,hx,y,hy,hne,rfl,Third.mem_cross.mpr ⟨a,ha,b,hb,hab,rfl⟩⟩

end BandGap

end Directions
