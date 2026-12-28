module

public import Directions.Occupancy.HyperAtom
public import Directions.Occupancy.Dense

/-!
# Only the square of one thin coset can fail to fill

The total number of holes in the occupied cosets is less than one coset.
Every mixed product is therefore complete, and at most one input coset
can have size at most half its capacity.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Signed

variable {G : Type*} [CommGroup G] [DecidableEq G]
variable {A U H : Finset G} {f : G →* G} {u v z : G}

def part (A H : Finset G) (u : G) := A ∩ translate u H

theorem part_sub : part A H u ⊆ A := inter_subset_left

theorem QuotientBy.part_eq (hf : QuotientBy H f) (hx : z ∈ part A H u) :
    f z = f u := (hf.eq_iff ..).mpr (mem_inter.mp hx).2

theorem QuotientBy.same (hf : QuotientBy H f) (he : f u = f v) : part A H u = part A H v := by
  rw [part, part, hf.group.coset_eq ((hf.eq_iff ..).mp he)]

theorem single_size (hh : IsFiniteSubgroup H) (hu : u ∈ A) :
    A.card + H.card ≤ (part A H u).card + (A*H).card := by
  have hle := card_le_card (union_subset (subset_mul_left A hh.one_mem) (translate_subset_mul hu))
  have ht := card_inter_add_card_union A (translate u H)
  rw [card_translate] at ht
  unfold part
  omega

theorem QuotientBy.pair_size (hf : QuotientBy H f) (hu : u ∈ A) (hv : v ∈ A)
    (hne : f u ≠ f v) :
    A.card + 2*H.card ≤ (part A H u).card + (part A H v).card + (A*H).card := by
  let W := translate u H ∪ translate v H
  have hd := hf.group.disjoint_of_ne (show translate u H ≠ translate v H by
    intro he
    exact hne ((hf.eq_iff ..).mpr (he ▸ self_mem_translate hf.group.one_mem)))
  have hc : W.card = 2*H.card := by
    rw [show W = _ from rfl, card_union_of_disjoint hd,card_translate,card_translate,two_mul]
  have hs : W ⊆ A*H := union_subset (translate_subset_mul hu) (translate_subset_mul hv)
  have hle := card_le_card (union_subset (subset_mul_left A hf.group.one_mem) hs)
  have he : (A ∩ W).card = (part A H u).card + (part A H v).card := by
    unfold W part
    rw [inter_union_distrib_left, card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right)]
  have := card_inter_add_card_union A W
  omega

theorem sparse_pair (hh : IsFiniteSubgroup H) (hc : z ∈ translate (u*v) H) (hn : z ∉ A*A) :
    (part A H u).card + (part A H v).card ≤ H.card := by
  let X := part A H u
  let Y := part A H v
  have hd : Disjoint X (translate z Y⁻¹) := by
    refine disjoint_left.mpr fun t ht ht' => ?_
    obtain ⟨w, hw, rfl⟩ := mem_translate_iff.mp ht'
    obtain ⟨y, hy, rfl⟩ := mem_inv.mp hw
    have := mul_mem_mul (part_sub ht) (part_sub hy)
    exact hn (by rwa [inv_mul_cancel_right] at this)
  have hs : X ∪ translate z Y⁻¹ ⊆ translate u H :=
    union_subset inter_subset_right (hh.complementary hc inter_subset_right)
  have := card_le_card hs
  rwa [card_union_of_disjoint hd, card_translate, card_inv, card_translate] at this

def Thin (A H : Finset G) (u : G) := 2*(part A H u).card ≤ H.card

theorem QuotientBy.sparse (hf : QuotientBy H f) (hh : Hyper U A H)
    (hz : z ∈ (A*A*H) \ (A*A)) : ∃ u ∈ A, Thin A H u ∧ f z = f (u*u) := by
  obtain ⟨hz, hn⟩ := mem_sdiff.mp hz
  obtain ⟨w, hw, t, ht, rfl⟩ := mem_mul.mp hz
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hw
  have hmem : u*v*t ∈ translate (u*v) H := mem_translate ht
  have hs := sparse_pair hf.group hmem hn
  have he : f u = f v := by
    by_contra hne
    have := hf.pair_size hu hv hne
    have := hh.low
    omega
  rw [hf.same (A := A) he.symm] at hs
  have heq := (hf.eq_iff ..).mpr hmem
  rw [map_mul f u v, ← he, ← map_mul] at heq
  exact ⟨u,hu,by unfold Thin; omega,heq⟩

theorem QuotientBy.missing_sub (hf : QuotientBy H f) (hh : Hyper U A H)
    (hu : u ∈ A) (hl : Thin A H u) :
    (A*A*H) \ (A*A) ⊆ translate (u*u) H := by
  intro t ht
  obtain ⟨v,hv,hlv,he⟩ := hf.sparse hh ht
  have h : f v = f u := by
    by_contra hn
    have := hf.pair_size hv hu hn
    have := hh.low
    unfold Thin at *
    omega
  rw [← hf.eq_iff, he, map_mul, map_mul, h]

theorem QuotientBy.loss (hf : QuotientBy H f) (hh : Hyper U A H) :
    (A*A*H).card + A.card ≤ (A*A).card + (A*H).card := by
  have hs := subset_mul_left (A*A) hh.group.one_mem
  have hc := card_sdiff_add_card_eq_card hs
  rcases ((A*A*H) \ (A*A)).eq_empty_or_nonempty with h | ⟨z,hz⟩
  · rw [h, card_empty] at hc
    have := card_le_card (subset_mul_left A hh.group.one_mem)
    omega
  obtain ⟨u,hu,hl,_⟩ := hf.sparse hh hz
  have hdis : Disjoint ((A*A*H) \ (A*A)) (translate u (part A H u)) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2
      (translate_subset_mul hu (translate_mono _ part_sub h'))
  have hsub : translate u (part A H u) ⊆ translate (u*u) H := by
    rw [← translate_trans]
    exact translate_mono _ inter_subset_right
  have hx := card_le_card (union_subset (hf.missing_sub hh hu hl) hsub)
  rw [card_union_of_disjoint hdis, card_translate, card_translate] at hx
  have := single_size hh.group hu
  omega

end Signed

end Directions
