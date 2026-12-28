module

public import Directions.Occupancy.UnitGroup

/-!
# A structural dichotomy for few directions on a circle

Normalize one point to 1 by rotation. Either all points lie on one regular
polygon, or they lie on two rotated copies of the same regular polygon. In the
second case the pairwise chord directions fill exactly three cosets.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

structure OneLayer (A : Finset ℂ) (h : ℕ) : Prop where
  sub : A ⊆ roots h
  dense : h + 2 < 2 * A.card
  dirs : codes A = layer h (-1)

structure TwoLayers (A : Finset ℂ) (h : ℕ) (g : ℂ) : Prop where
  mem : g ∈ A
  nontrivial : g ^ h ≠ 1
  square : (g ^ h) ^ 2 ≠ 1
  sub : A ⊆ roots h ∪ layer h g
  dense : 3 * h + 2 < 2 * A.card
  dirs : codes A = layer h (-1) ∪ layer h (-g) ∪ layer h (-(g ^ 2))
  card : (codes A).card = 3 * h

variable {A : Finset ℂ} {h : ℕ} {g : ℂ}

theorem OneLayer.card (hc : OneLayer A h) (h0 : 0 < h) : (codes A).card = h := by
  rw [hc.dirs, card_layer h0 (by norm_num : (-1 : ℂ) ≠ 0)]

theorem OneLayer.size (hc : OneLayer A h) (h0 : 0 < h) : A.card ≤ h :=
  (card_le_card hc.sub).trans_eq (card_roots h0)

theorem TwoLayers.size (hc : TwoLayers A h g) (h0 : 0 < h) (hg : g ≠ 0) :
    A.card ≤ 2 * h := by
  have := card_le_card hc.sub
  rwa [card_union_of_disjoint (roots_disjoint_layer h0 hg hc.nontrivial), card_roots h0,
    card_layer h0 hg, ← two_mul] at this

theorem circle_structure (hu : ∀ x ∈ A, ‖x‖ = 1) (h1 : 1 ∈ A)
    (hn : productThreshold ≤ A.card) (hm : 50 * (codes A).card ≤ 81 * A.card) :
    ∃ h : ℕ, 0 < h ∧ (OneLayer A h ∨ ∃ g, TwoLayers A h g) := by
  obtain ⟨S, rfl⟩ := exists_lift hu
  rw [card_codes_units hu, card_coords] at hm
  rw [card_coords] at hn
  have hs : (1 : ℂˣ) ∈ S := mem_coords.mp h1
  obtain ⟨H, hh, hc⟩ := small_restricted square_bound_units hs hn hm
  refine ⟨H.card, card_pos.mpr hh.nonempty, ?_⟩
  rcases hc with ⟨hsub, hd, he⟩ | ⟨u, hu', hne, hsq, hsub, hd, he⟩
  · refine Or.inl ⟨?_, by rwa [card_coords], ?_⟩
    · rw [← hh.coords_eq_roots]
      exact coords_mono hsub
    · rw [codes_units hu, he, hh.coords_eq_roots, neg_roots]
  · refine Or.inr ⟨↑u, mem_coords.mpr hu', hh.pow_ne_one hne, ?_, ?_, by rwa [card_coords],
      ?_, ?_⟩
    · have := hh.pow_ne_one hsq
      rwa [Units.val_mul, mul_pow, ← pow_two] at this
    · have := coords_mono hsub
      rwa [coords_union, hh.coords_eq_roots, hh.coords_translate] at this
    · rw [codes_units hu, he, coords_union, coords_union, hh.coords_eq_roots, hh.coords_translate,
        hh.coords_translate, image_union, image_union, neg_roots, neg_layer, neg_layer,
        Units.val_mul, ← pow_two]
    · rw [card_codes_units hu, he, hh.card_three_cosets hne hsq]

theorem circle_size_lower (hu : ∀ x ∈ A, ‖x‖ = 1) (h0 : 0 < h)
    (hc : OneLayer A h ∨ ∃ g, TwoLayers A h g) :
    A.card ≤ 2 * h ∧ A.card ≤ (codes A).card ∧ (codes A).card ≤ 3 * h := by
  rcases hc with hs | ⟨g, hd⟩
  · have := hs.size h0
    rw [hs.card h0]
    omega
  · have := hd.size h0 (unit_ne (hu _ hd.mem))
    rw [hd.card]
    omega

end Directions
