module

public import Directions.Occupancy.Match
public import Directions.Occupancy.FullOverlap
public import Directions.Occupancy.Centre
public import Directions.Occupancy.CircleExceptions

/-!
# There are at most two off-centre exceptions to a large circle

Two different exceptions must be antipodes. A centre in addition to
the other two would already require at least twice the circle size.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace DoubleFan

variable {A P : Finset ℂ} {p q : ℂ} {h : ℕ}

def fresh (A : Finset ℂ) (p : ℂ) := A.image (fan p) \ codes A

theorem fresh_subset (hs : A ⊆ P) (hp : p ∈ P) (hn : p ∉ A) :
    fresh A p ⊆ codes P \ codes A := by
  intro d hd
  obtain ⟨hm,hne⟩ := mem_sdiff.mp hd
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
  exact mem_sdiff.mpr ⟨code_sub_mem (hs ht) hp (fun he => hn (he ▸ ht)),hne⟩

theorem fresh_size (hg : General P) (hs : A ⊆ P) (hp : p ∈ P) (hn : ‖p‖ ≠ 1)
    (hh : 0 < h) (ha : OneLayer A h) :
    2*A.card ≤ h + (fresh A p).card + 2 := by
  have hpa : p ∉ A := fun he => hn (roots_unit hh (ha.sub he))
  let V := A.filter (fun t => fan p t ∈ codes A)
  have hu := Chord.overlap_bound (T := V) hg hs hp hn hh ha.sub (filter_subset ..)
    (fun _ ht => by rw [← ha.dirs]; exact (mem_filter.mp ht).2)
  let B := A.filter (fun t => fan p t ∉ codes A)
  have hl : B.image (fan p) ⊆ fresh A p := by
    refine image_subset_iff.mpr fun t ht => ?_
    exact mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
  have hc := card_le_card hl
  rw [card_image_of_injOn (hg.fan_injective hp ((filter_subset ..).trans hs)
    (fun he => hpa (mem_filter.mp he).1))] at hc
  change B.card ≤ (fresh A p).card at hc
  have : V.card + B.card = A.card :=
    card_filter_add_card_filter_not (s := A) (fun t => fan p t ∈ codes A)
  omega

theorem fresh_inter (hg : General P) (hs : A ⊆ P) (hp : p ∈ P) (hq : q ∈ P)
    (hp' : ‖p‖ ≠ 1) (hq' : ‖q‖ ≠ 1)
    (hh : 0 < h) (ha : OneLayer A h) :
    4*A.card ≤ h + (codes P).card + (fresh A p ∩ fresh A q).card + 4 := by
  have h₁ := fresh_size hg hs hp hp' hh ha
  have h₂ := fresh_size hg hs hq hq' hh ha
  have hl := card_le_card (union_subset
    (fresh_subset hs hp (fun he => hp' (roots_unit hh (ha.sub he))))
    (fresh_subset hs hq (fun he => hq' (roots_unit hh (ha.sub he)))))
  have hm := card_sdiff_add_card_eq_card (codes_mono hs)
  rw [ha.card hh] at hm
  have := card_union_add_card_inter (fresh A p) (fresh A q)
  omega

theorem fresh_matches (hu : ∀ t ∈ A, ‖t‖ = 1) (p q : ℂ) :
    ∃ x y, Matches (fresh A p ∩ fresh A q) A p q x y := by
  have ex (d) (hd : d ∈ fresh A p ∩ fresh A q) :=
    mem_image.mp (mem_sdiff.mp (mem_inter.mp hd).1).1
  have ey (d) (hd : d ∈ fresh A p ∩ fresh A q) :=
    mem_image.mp (mem_sdiff.mp (mem_inter.mp hd).2).1
  choose! x hx using ex
  choose! y hy using ey
  exact ⟨x,y,hu,hx,hy⟩

theorem unique_up_to_sign (hg : General P) (hs : A ⊆ P)
    (hp : p ∈ P) (hq : q ∈ P) (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (hp' : ‖p‖ ≠ 1) (hq' : ‖q‖ ≠ 1)
    (hh : 0 < h) (ha : OneLayer A h) (hle : 2*h ≤ 3*A.card)
    (hn : 10^16 ≤ A.card) (hm : 10*(codes P).card ≤ 21*A.card) :
    p = q ∨ p = -q := by
  by_contra! he
  have hf := fresh_inter hg hs hp hq hp' hq' hh ha
  obtain ⟨x,y,hxy⟩ := fresh_matches (fun _ ht => roots_unit hh (ha.sub ht)) p q
  have := hxy.sparse hh ha.sub (by omega) hp0 hq0 hp' hq' he.1 he.2 hn
  omega

theorem only_two (hg : General P) (h1 : 1 ∈ onCircle P) (hn : 10^16 ≤ (onCircle P).card)
    (hm : 10*(codes P).card ≤ 21*(onCircle P).card)
    (hp : p ∈ P) (hp0 : p ≠ 0) (hp' : ‖p‖ ≠ 1) :
    ∃ h, 0 < h ∧ OneLayer (onCircle P) h ∧ 2*h < 3*(onCircle P).card ∧
      P \ onCircle P ⊆ {0,p,-p} := by
  have hs : onCircle P ⊆ P := filter_subset ..
  have hu := onCircle_unit P
  have hc := Grid.forced_small_chords_wide hg hs hu hp hp0 hp' hn hm
  obtain ⟨h,hh,ha | ⟨g,ha⟩⟩ := circle_structure hu h1
    (by unfold productThreshold; omega) (by omega)
  · rw [ha.card hh] at hc
    refine ⟨h,hh,ha,hc,?_⟩
    intro q hq
    obtain ⟨hq,hne⟩ := mem_sdiff.mp hq
    rw [mem_insert,mem_insert,mem_singleton]
    by_cases he : q = 0
    · exact Or.inl he
    have hq' : ‖q‖ ≠ 1 := fun he => hne (mem_filter.mpr ⟨hq,he⟩)
    exact Or.inr (unique_up_to_sign hg hs hq hp he hp0 hq' hp' hh ha hc.le hn hm)
  · have := ha.size hh (unit_ne (hu _ ha.mem))
    rw [ha.card] at hc
    omega

theorem at_most_three (hg : General P) (h1 : 1 ∈ onCircle P) (hn : 10^16 ≤ (onCircle P).card)
    (hm : 10*(codes P).card ≤ 21*(onCircle P).card)
    (hp : p ∈ P) (hp0 : p ≠ 0) (hp' : ‖p‖ ≠ 1) :
    (P \ onCircle P).card ≤ 3 := by
  obtain ⟨_,_,_,_,hs⟩ := only_two hg h1 hn hm hp hp0 hp'
  have hc := (card_le_card hs).trans (card_insert_le ..)
  have := card_le_two (a := p) (b := -p)
  omega

theorem normalized_seven (hg : General P) (h1 : 1 ∈ onCircle P)
    (hn : 10^16 ≤ (onCircle P).card)
    (hm : 10*(codes P).card ≤ 21*(onCircle P).card)
    (hl : (codes P).card + 7 ≤ 2*P.card) :
    ∀ p ∈ P, p = 0 ∨ ‖p‖ = 1 := by
  intro p hp
  by_contra! he
  obtain ⟨h,hh,ha,_,hs⟩ := only_two hg h1 hn hm hp he.1 he.2
  have hb := at_most_three hg h1 hn hm hp he.1 he.2
  have ht : onCircle P ⊆ P := filter_subset ..
  have hc := card_sdiff_add_card_eq_card ht
  by_cases hz : 0 ∈ P
  · have hi := insert_subset hz ht
    have hu := onCircle_unit P
    have := (ha.large hh ((hg.mono hi).antipodeFree hu) hu).trans (card_le_card (codes_mono hi))
    omega
  have hs' : P \ onCircle P ⊆ {p,-p} := by
    intro q hq
    exact (mem_insert.mp (hs hq)).resolve_left (fun he => hz (he ▸ (mem_sdiff.mp hq).1))
  have := (card_le_card hs').trans card_le_two
  have := one_layer_external hg ht hp he.2 hh ha
  omega

end DoubleFan

end Directions
