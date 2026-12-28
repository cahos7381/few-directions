module

public import Directions.Occupancy.Centre
public import Directions.Occupancy.Affine

/-!
# Exact value and stability when the exceptional point is the centre

All the conclusions are stated for real affine geometry. In particular
the number of points deleted in the stability statement is a set difference,
and the direction count is the number of distinct real one-dimensional spaces.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

/-- All points except p lie on an ellipse whose centre is p. -/
def CentredEllipse (P : Finset ℂ) (p : ℂ) : Prop :=
  ∃ F : PlaneMap, F p = 0 ∧ ∀ x ∈ P, x ≠ p → ‖F x‖ = 1

/-- The model after deleting some of the polygon vertices. -/
structure InModel (P : Finset ℂ) (p : ℂ) (h : ℕ) : Prop where
  odd : Odd h
  centre : p ∈ P
  directions : (lines P).card = 3 * h
  embedding : ∃ F : PlaneMap, F p = 0 ∧ P.image F ⊆ model h

variable {P A : Finset ℂ} {p : ℂ} {n h : ℕ}

theorem InModel.size (hm : InModel P p h) : P.card ≤ 2 * h + 1 := by
  obtain ⟨F, _, hs⟩ := hm.embedding
  have := card_le_card hs
  rwa [card_model hm.odd.pos hm.odd, card_image_of_injective _ F.injective] at this

theorem InModel.ellipse (hm : InModel P p h) : CentredEllipse P p := by
  obtain ⟨F, hp, hs⟩ := hm.embedding
  refine ⟨F, hp, fun x hx hn => ?_⟩
  have ht := hs (mem_image_of_mem F hx)
  exact rim_unit hm.odd.pos ((mem_insert.mp ht).resolve_left
    (fun he => hn (F.injective (he.trans hp.symm))))

theorem InModel.lower (hm : InModel P p h) : 3 * orderFor P.card ≤ (lines P).card := by
  rw [hm.directions]
  exact Nat.mul_le_mul_left _ (orderFor_min hm.odd hm.size)

theorem InModel.stability (hm : InModel P p h) :
    ∃ F : PlaneMap, F p = 0 ∧ P.image F ⊆ model h ∧
      3 * (model h \ P.image F).card =
        3 * (2 * orderFor P.card + 1 - P.card) + 2 * ((lines P).card - 3 * orderFor P.card) ∧
      3 * (model h \ P.image F).card ≤ 9 + 2 * ((lines P).card - 3 * orderFor P.card) := by
  obtain ⟨F, hp, hs⟩ := hm.embedding
  refine ⟨F, hp, hs, ?_⟩
  rw [card_sdiff_of_subset hs, card_model hm.odd.pos hm.odd, card_image_of_injective _ F.injective]
  have := hm.lower
  have := hm.directions
  have := hm.size
  have := orderFor_bounds P.card
  omega

theorem InModel.gap (hm : InModel P p h) :
    ∃ k : ℕ, (lines P).card = 3 * orderFor P.card + 6 * k := by
  have hle := orderFor_min hm.odd hm.size
  obtain ⟨l, hl⟩ := hm.odd
  obtain ⟨j, hj⟩ := orderFor_odd P.card
  exact ⟨l - j, by rw [hm.directions]; omega⟩

theorem InModel.of_affine {F : PlaneMap} (hm : InModel (P.image F) (F p) h) :
    InModel P p h := by
  obtain ⟨G, hg, hs⟩ := hm.embedding
  have hp : p ∈ P := by
    obtain ⟨x, hx, he⟩ := mem_image.mp hm.centre
    exact F.injective he ▸ hx
  refine ⟨hm.odd, hp, by rw [← card_lines_affine F, hm.directions], F.trans G, hg, ?_⟩
  rw [image_image] at hs
  exact hs

theorem normalize_circle (hu : ∀ x ∈ A, ‖x‖ = 1) (ha : A.Nonempty) :
    ∃ F : PlaneMap, F 0 = 0 ∧ (∀ x, ‖F x‖ = ‖x‖) ∧ 1 ∈ A.image F := by
  obtain ⟨x, hx⟩ := ha
  have hv : ‖conj x‖ = 1 := by rw [norm_conj, hu x hx]
  refine ⟨multiplyBy _ (unit_ne hv), by simp, fun y => ?_, ?_⟩
  · rw [multiplyBy_apply, norm_mul, hv, one_mul]
  · exact mem_image.mpr ⟨x, hx, (mul_comm ..).trans (unit_conj (hu x hx))⟩

theorem CentredEllipse.normal (he : CentredEllipse P p) (hp : p ∈ P) (hn : 2 ≤ P.card) :
    ∃ (F : PlaneMap) (A : Finset ℂ), F p = 0 ∧ P.image F = insert 0 A ∧ A.card + 1 = P.card ∧
      1 ∈ A ∧ ∀ x ∈ A, ‖x‖ = 1 := by
  obtain ⟨F, hf, hu⟩ := he
  let B := (P.erase p).image F
  have hb : B.card + 1 = P.card := by
    rw [show B = (P.erase p).image F from rfl, card_image_of_injective _ F.injective,
      card_erase_of_mem hp]; omega
  have hb' : ∀ x ∈ B, ‖x‖ = 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact hu _ (mem_erase.mp hy).2 (mem_erase.mp hy).1
  obtain ⟨G, hg, hn', h1⟩ := normalize_circle hb' (card_pos.mp (by omega))
  refine ⟨F.trans G, B.image G, by change G (F p) = 0; rwa [hf], ?_,
    by rwa [card_image_of_injective _ G.injective], h1, ?_⟩
  · change P.image (G ∘ F) = _
    rw [← image_image, ← insert_erase hp, image_insert, image_insert, hf, hg]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rw [hn', hb' y hy]

theorem centred_classification (hg : General P) (hp : p ∈ P) (he : CentredEllipse P p)
    (hn : productThreshold + 1 ≤ P.card) (hm : 5 * (lines P).card ≤ 8 * P.card) :
    ∃ h : ℕ, InModel P p h := by
  have hn' : 300 ≤ productThreshold := by decide
  obtain ⟨F, A, hf, heq, hc, h1, hu⟩ := he.normal hp (by omega)
  have hg' := hg.image_affine F
  have hcard := card_codes_affine F P
  rw [heq] at hg' hcard
  rw [card_lines] at hm
  obtain ⟨h, ho, _, hd, c, hcu, hs⟩ := centred_structure hu h1 hg' (by omega) (by omega)
  let G := multiplyBy c (unit_ne hcu)
  refine ⟨h, ho, hp, by rw [card_lines, ← hcard, hd], F.trans G, ?_, ?_⟩
  · change G (F p) = 0
    simp [hf, G]
  · change P.image (G ∘ F) ⊆ _
    rw [← image_image, heq, image_insert, model, show G 0 = 0 by simp [G]]
    exact insert_subset_insert _ (image_subset_iff.mpr hs)

theorem upper_model (hn : 6 ≤ n) :
    ∃ P : Finset ℂ, P.card = n ∧ General P ∧ SingleInterior P 0 ∧
      InModel P 0 (orderFor n) ∧ ¬OnConic P := by
  have h1 : 3 ≤ orderFor n := by unfold orderFor; omega
  have h2 : orderFor n + 2 ≤ n := by unfold orderFor; omega
  obtain ⟨P, hc, hg, hi, hm, he, hs⟩ :=
    upper_interval_subset h1 (orderFor_odd n) hn h2 (orderFor_bounds n).1
  exact ⟨P, hc, hg, hi, ⟨orderFor_odd _, hi.1, hm, AffineEquiv.refl _ _, rfl,
    by change P.image id ⊆ _; rwa [image_id]⟩, he⟩

theorem centred_lower (hg : General P) (hp : p ∈ P) (he : CentredEllipse P p)
    (hn : productThreshold + 1 ≤ P.card) : 3 * orderFor P.card ≤ (lines P).card := by
  by_cases hm : 5 * (lines P).card ≤ 8 * P.card
  · obtain ⟨h, hs⟩ := centred_classification hg hp he hn hm
    exact hs.lower
  · have hle : 300 ≤ productThreshold := by decide
    have := orderFor_bounds P.card
    omega

end Directions
