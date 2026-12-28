module

public import Directions.Reduction.BandGapAtomSeparate

/-!
# A positive cluster at one site charges every incident direction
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

theorem parcel_fans (hg : General P) (hr : 0 < r) (hs : Spaced V r)
    (hd : 0 < δ) (hs' : Spaced (codes V) δ) (hf : Faithful V r δ)
    (hm : ∀ z ∈ V, (parcel P r z).Nonempty)
    (hx : x ∈ V) {T : Finset ℂ}
    (hT : ∀ d ∈ T, ∃ y ∈ V, x ≠ y ∧ code (x-y) = d) :
    T.card * (parcel P r x).card ≤ (lines P).card := by
  let F := Occupancy.spanCodes P V (parcel P r)
  have hsub : T ⊆ codes V := by
    intro d h
    obtain ⟨y,hy,hne,rfl⟩ := hT d h
    exact code_sub_mem hx hy hne
  have hdis : (↑T : Set ℂ).PairwiseDisjoint F :=
    (Occupancy.span_disjoint P (parcel_apart P hs' hd hf)).subset hsub
  have hcount (d) (hd : d ∈ T) : (parcel P r x).card ≤ (F d).card := by
    obtain ⟨y,hy,hne,rfl⟩ := hT d hd
    exact parcel_span hg hs hr hm hx hy hne
  calc
    _ = ∑ _ ∈ T, (parcel P r x).card := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ d ∈ T, (F d).card := sum_le_sum hcount
    _ = (T.biUnion F).card := (card_biUnion hdis).symm
    _ ≤ _ := by
      rw [card_lines]
      exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)

def rays (S : Set ℂ) (x : ℂ) :=
  {d : ℂ | ∃ y ∈ S, x ≠ y ∧ code (x-y) = d}

theorem witness_sites {S : Set ℂ} (hx : x ∈ S) {T : Finset ℂ}
    (ht : (T : Set ℂ) ⊆ rays S x) :
    ∃ V : Finset ℂ, x ∈ V ∧ (∀ y ∈ V, y ∈ S) ∧ ∀ d ∈ T, ∃ y ∈ V,
      x ≠ y ∧ code (x-y) = d := by
  have hh (d) (hd : d ∈ T) : ∃ y ∈ S, x ≠ y ∧ code (x-y) = d := ht hd
  choose! y hy hv using hh
  refine ⟨insert x (T.image y),mem_insert_self .., ?_,?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl | h
    · exact hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    exact hy d hd
  exact fun d hd => ⟨y d,mem_insert_of_mem (mem_image_of_mem y hd),hv d hd⟩

end BandGap

end Directions
