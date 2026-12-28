module

public import Directions.Occupancy.TwoAtom

/-!
# Elementary growth estimates for a Sidon two-atom

Two distinct translates cover at least 2k-1 points, three at least 3k-3.
This suffices for the one-atom estimate and the dual two-atom argument.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace TwoAtom

variable {G : Type*} [CommGroup G] [DecidableEq G]
variable {U A X Y D : Finset G}

theorem Sidon.two (hs : Sidon U X) (hy : Y ⊆ U) (ht : 2 ≤ Y.card) :
    2*X.card ≤ (X*Y).card + 1 := by
  obtain ⟨x, hx, y, hy', hne⟩ := one_lt_card.mp ht
  have h := hs x (hy hx) y (hy hy') hne
  have hl := card_le_card (union_subset (translate_subset_mul (B := X) hx) (translate_subset_mul hy'))
  have hh := card_union_add_card_inter (translate x X) (translate y X)
  rw [card_translate, card_translate] at hh
  rw [mul_comm X Y]
  omega

theorem Sidon.three (hs : Sidon U X) (hy : Y ⊆ U) (ht : 3 ≤ Y.card) :
    3*X.card ≤ (X*Y).card + 3 := by
  obtain ⟨x, hx, y, hy', z, hz, hxy, hxz, hyz⟩ := two_lt_card.mp ht
  have hl := card_le_card (union_subset (union_subset (translate_subset_mul (B := X) hx)
    (translate_subset_mul hy')) (translate_subset_mul hz))
  have h1 := card_union_add_card_inter (translate x X) (translate y X)
  have h2 := card_union_add_card_inter (translate x X ∪ translate y X) (translate z X)
  rw [card_translate, card_translate] at h1
  rw [card_translate, union_inter_distrib_right] at h2
  have := card_union_le (translate x X ∩ translate z X) (translate y X ∩ translate z X)
  have := hs x (hy hx) y (hy hy') hxy
  have := hs x (hy hx) z (hy hz) hxz
  have := hs y (hy hy') z (hy hz) hyz
  rw [mul_comm X Y]
  omega

theorem Generates.two_cosets (hg : Generates U X) (h1 : 1 ∈ X)
    (hd : IsFiniteSubgroup D) (hs : D ⊆ U) (hp : ¬U ⊆ D) :
    2 * D.card ≤ (X*D).card := by
  obtain ⟨x, hx, hn⟩ := not_subset.mp (show ¬X ⊆ D from fun h => hp (hg D hs hd h))
  have ht := card_le_card (union_subset (subset_mul_right D h1) (translate_subset_mul hx))
  rwa [hd.card_two_cosets hn] at ht

theorem Valid.proper (hy : Valid U A Y) (h1 : 1 ∈ A) : ¬ U ⊆ Y := by
  intro he
  have := card_le_card (he.trans (subset_mul_right _ h1))
  have := hy.ext
  omega

/-- Interchange the summands. A minimizing two-atom for X must either
be a subgroup, or give a second Sidon bound in the reverse direction. -/
theorem Sidon.small (hs : Sidon U X) (hu : IsFiniteSubgroup U) (hx : X ⊆ U)
    (hg : Generates U X) (h1 : 1 ∈ X) (hn : 2 ≤ X.card)
    (hv : Valid U X A) (hl : (X*A).card < X.card + A.card) : X.card = 2 := by
  obtain ⟨Y, hy, hy1⟩ := normalized hu h1 hv
  have hk := hy.least _ hv
  have ht := hs.two hy.sub hy.big
  have hc := hy.big
  rcases hy.subgroup_or_sidon hu hx hy1 with hd | hd
  · have := hg.two_cosets h1 hd hy.sub (hy.toValid.proper h1)
    omega
  have ht' := hd.two hx hn
  rw [mul_comm Y X] at ht'
  by_contra h
  have := hs.three hy.sub (by omega)
  omega

theorem Sidon.growth (hs : Sidon U X) (hu : IsFiniteSubgroup U)
    (hx : X ⊆ U) (hg : Generates U X) (h1 : 1 ∈ X)
    (hy : Y ⊆ U) (hne : Y.Nonempty) (hp : ¬ U ⊆ X*Y) :
    X.card + Y.card ≤ (X*Y).card + 1 := by
  obtain ⟨x, hxu, hxn⟩ := not_subset.mp hp
  have hx' : ∀ x ∈ X, x ∈ hu.subgroup := fun _ h => hx h
  have hv : Atom.Admissible hu.subgroup X Y :=
    ⟨hne, fun _ h => hy h, x, hxu, hxn⟩
  obtain ⟨Z, hz⟩ := Atom.exists_minimal h1 hv
  obtain ⟨z, hz'⟩ := hz.ne
  let D := translate z⁻¹ Z
  have hm : Atom.Minimal hu.subgroup X D := hz.translate (hu.inv_mem (hz.sub z hz'))
  have hD : 1 ∈ D := by simpa using mem_translate (x := z⁻¹) hz'
  have hd := hm.subgroup hx' hD
  have hs' : D ⊆ U := fun _ h => hm.sub _ h
  have hp' : ¬ U ⊆ D := by
    obtain ⟨y, hy, hn⟩ := hm.gap
    exact fun he => hn (subset_mul_right _ h1 (he hy))
  have hk := hm.least _ hv
  by_cases ht : 2 ≤ D.card
  · have := hs.two hs' ht
    have := hg.two_cosets h1 hd hs' hp'
    omega
  have := card_le_card (subset_mul_left X hD)
  omega

end TwoAtom

end Directions
