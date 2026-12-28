module

public import Directions.Occupancy.OccupancyGap

/-!
# An odd surplus forces missing directions at all but two boundary points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Occupancy

open scoped Classical
variable {P V T : Finset ℂ}

def skipped (P V : Finset ℂ) := (codes P).biUnion (missing P V)

theorem skipped_le (P V : Finset ℂ) : (skipped P V).card ≤ debt P V :=
  card_biUnion_le

theorem skipped_mono (hs : T ⊆ V) (P : Finset ℂ) : skipped P T ⊆ skipped P V := by
  intro x hx
  obtain ⟨d,hd,hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨d,hd,filter_subset_filter _ (shadow_mono hs d) hx⟩

theorem no_skips (hs : T ⊆ V \ skipped P V) : debt P T = 0 := by
  have ht : T ⊆ V := hs.trans sdiff_subset
  refine sum_eq_zero fun d hd => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
  intro x hx
  have hv := (mem_sdiff.mp (mem_filter.mp hx).1).1
  exact (mem_sdiff.mp (hs hv)).2
    (skipped_mono ht P (mem_biUnion.mpr ⟨d,hd,hx⟩))

theorem unskipped (hg : General P) (hs : V ⊆ P) (hc : marked V = ∅)
    (ho : Odd ((lines P).card-P.card)) :
    (V \ skipped P V).card ≤ 2 := by
  by_contra! he
  obtain ⟨T,ht,hk⟩ := exists_subset_card_eq (by omega : 3 ≤ (V \ skipped P V).card)
  have hv := ht.trans (sdiff_subset (s:=V) (t:=skipped P V))
  have hT : marked T = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr (fun x hx => ?_)
    obtain ⟨hx,hi⟩ := mem_filter.mp hx
    have h : x ∈ marked V := mem_filter.mpr
      ⟨hv hx,interior_mono (convexHull_mono (coe_subset.mpr hv)) hi⟩
    rw [hc] at h
    exact notMem_empty _ h
  have h := balance hg (hv.trans hs) hk.ge
  rw [no_skips ht,hT,card_empty,hk] at h
  obtain ⟨k,hk'⟩ := ho
  omega

theorem parity (hg : General P) (hs : V ⊆ P) (hc : marked V = ∅)
    (ho : Odd ((lines P).card-P.card)) : V.card-2 ≤ debt P V := by
  have hb := unskipped hg hs hc ho
  have ht := card_sdiff_add_card_inter V (skipped P V)
  have hl := (card_le_card (show V ∩ skipped P V ⊆ skipped P V from inter_subset_right)).trans
    (skipped_le P V)
  omega

end Occupancy

end Directions
