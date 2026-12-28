module

public import Directions.Occupancy.ViewPeel

/-!
# At most one conic can capture more than half the anchors by over two
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid

variable {R : Finset ℝ} {P S O A B : Finset ℂ} {i j k L b : ℕ} {I : Finset ℕ} {p q : ℂ}

namespace Scene

variable (a : Scene S P R) {q r : Coeff}

theorem unique (hI : ∀ i ∈ I, i+2 < S.card)
    (hq : q ≠ 0) (hr : I.card-4 > 2*(a.avoid I r).card)
    (hp : eval p q = 0) (ht : eval p r ≠ 0) :
    I.card-4 ≤ 2*(a.avoid I q).card := by
  let J := I \ (a.avoid I q ∪ a.avoid I r)
  have hs : J ⊆ range S.card := by
    intro i hi
    have := hI i (mem_sdiff.mp hi).1
    exact mem_range.mpr (by omega)
  have hJ : J.image a.g.v ⊆ S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact a.g.mem i (mem_range.mp (hs hi))
  have hv (x) (hx : x ∈ J.image a.g.v) :
      eval x q = 0 ∧ eval x r = 0 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨h,hn⟩ := mem_sdiff.mp hi
    simpa only [avoid,mem_union,mem_filter,h,true_and,not_or,not_not] using hn
  have hu : (J.image a.g.v).card ≤ 4 := by
    refine limit (a.g.gen.mono hJ) (fun _ hx => (hv _ hx).2) (Subset.refl _)
      (on_conic.mpr ⟨q,hq,?_⟩) ht
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hp
    exact (hv _ hx).1
  rw [card_image_of_injOn (a.g.inject.mono (coe_subset.mpr hs))] at hu
  have hsub : (a.avoid I q ∪ a.avoid I r) ⊆ I := union_subset (filter_subset ..) (filter_subset ..)
  have he : J.card + (a.avoid I q ∪ a.avoid I r).card = I.card := card_sdiff_add_card_eq_card hsub
  have := card_union_le (a.avoid I q) (a.avoid I r)
  omega

theorem majority (hI : ∀ i ∈ I, i+2 < S.card)
    (hm : ∀ q : Coeff, q ≠ 0 → b ≤ P.card-(locus P q).card) :
    ∃ O ⊆ P, b ≤ O.card ∧ a.Free I O := by
  by_cases hf : a.Free I P
  · have he := hm (fun _ => 1) (by intro h;simpa using congrFun h 0)
    exact ⟨P,Subset.refl _,by omega,hf⟩
  unfold Free at hf
  push Not at hf
  obtain ⟨r,hr,_,h⟩ := hf
  refine ⟨P \ locus P r,sdiff_subset,by rw [card_sdiff_of_subset (locus_subset ..)]; exact hm _ hr,?_⟩
  rintro q hq ⟨p,hp⟩
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  exact a.unique hI hq h hp' (fun he => hn (mem_filter.mpr ⟨hp,he⟩))

end Scene

end Views

end Directions
