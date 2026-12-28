module

public import Directions.Occupancy.Stability
public import Directions.Occupancy.OffCentre

/-!
# From a large ellipse to the exact model

Only a subset has to be on the ellipse. We require its cardinality to be
large in relation to the total number of directions of the original set.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {P A : Finset ℂ} {p : ℂ}

theorem unit_circle_forces_centre (hg : General P) (hp : p ∈ P) (hv : ¬Vertex P p)
    (hs : A ⊆ P) (hu : ∀ t ∈ A, ‖t‖ = 1) (h1 : 1 ∈ A) (hn : circleThreshold ≤ A.card)
    (hm : 50 * (codes P).card ≤ 81 * A.card) :
    p = 0 ∧ ∀ x ∈ P, x ≠ p → ‖x‖ = 1 := by
  have he : ∀ x ∈ P, x ≠ 0 → ‖x‖ = 1 := by
    intro x hx hx0
    by_contra hnu
    exact hx0 (no_off_centre hg hs hu h1 hn hm hx hnu)
  have hp0 : p = 0 := by
    by_contra h
    apply hv
    apply extreme_of_unit _ hp (he p hp h)
    intro x hx
    by_cases h0 : x = 0
    · simp [h0]
    exact (he x hx h0).le
  exact ⟨hp0, by rwa [hp0]⟩

theorem circleThreshold_ge : productThreshold ≤ circleThreshold := le_max_left ..

theorem circleThreshold_pos : 0 < circleThreshold :=
  lt_of_lt_of_le (by decide : 0 < productThreshold) circleThreshold_ge

theorem force_centred_ellipse (hg : General P) (hp : p ∈ P) (hv : ¬Vertex P p)
    (hs : A ⊆ P) (he : OnEllipse A)
    (hn : circleThreshold ≤ A.card) (hm : 50 * (lines P).card ≤ 81 * A.card) :
    CentredEllipse P p := by
  obtain ⟨F, hf⟩ := he
  have hu : ∀ t ∈ A.image F, ‖t‖ = 1 := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    exact hf _ hx
  have ha : (A.image F).Nonempty := card_pos.mp
    (by rw [card_image_of_injective _ F.injective]; exact circleThreshold_pos.trans_le hn)
  obtain ⟨G, _, hG, h1⟩ := normalize_circle hu ha
  let L := F.trans G
  have hu' : ∀ t ∈ A.image L, ‖t‖ = 1 := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    exact (hG (F x)).trans (hf _ hx)
  have hv' : ¬Vertex (P.image L) (L p) := fun h => hv ((vertex_iff L).mp h)
  have h1' : 1 ∈ A.image L := by rw [image_image] at h1; exact h1
  rw [card_lines] at hm
  obtain ⟨hl, hall⟩ := unit_circle_forces_centre (hg.image_affine L)
    (mem_image_of_mem L hp) hv' (image_mono L hs) hu' h1'
    (by rwa [card_image_of_injective _ L.injective])
    (by rwa [card_codes_affine, card_image_of_injective _ L.injective])
  exact ⟨L, hl, fun _ hx hne => hall _ (mem_image_of_mem L hx) (L.injective.ne hne)⟩

theorem ellipse_classification (hg : General P) (hi : SingleInterior P p) (hs : A ⊆ P)
    (he : OnEllipse A) (hn : circleThreshold ≤ A.card)
    (hm : 50 * (lines P).card ≤ 81 * A.card) (hl : 5 * (lines P).card ≤ 8 * P.card) :
    ∃ h : ℕ, InModel P p h := by
  have ht : productThreshold + 1 ≤ P.card := by
    have hlt : A.card < P.card := by
      by_contra! h
      exact hi.not_ellipse ((eq_of_subset_of_card_le hs h) ▸ he)
    exact (circleThreshold_ge.trans hn).trans_lt hlt
  exact centred_classification hg hi.1
    (force_centred_ellipse hg hi.1 hi.not_vertex hs he hn hm) ht hl

end Directions
