module

public import Directions.Occupancy.Deletions

/-!
# Both directions of the classification with no implicit admissibility test

When 4m < 7(n-1) and n is sufficiently large, every choice of the required
number of deleted vertices is admissible. This includes the converse assertions
about general position and interior.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {P Q : Finset ℂ} {p : ℂ} {h n m : ℕ}

theorem continuous_planeMap (F : PlaneMap) : Continuous F := by
  have he : (⇑F : ℂ → ℂ) = fun x => F.linear.toLinearMap x + F 0 :=
    funext (affine_linear F)
  rw [he]
  exact F.linear.toLinearMap.continuous_of_finiteDimensional.add continuous_const

theorem affine_interior_hull (F : PlaneMap) (P : Finset ℂ) :
    F '' interior (convexHull ℝ (P : Set ℂ)) = interior (convexHull ℝ (↑(P.image F) : Set ℂ)) := by
  rw [← affine_hull]
  exact (Homeomorph.mk F.toEquiv (continuous_planeMap F)
    (continuous_planeMap F.symm)).image_interior _

theorem SingleInterior.image_affine (hi : SingleInterior P p) (F : PlaneMap) :
    SingleInterior (P.image F) (F p) := by
  refine ⟨mem_image_of_mem F hi.1, ?_, Set.Subset.antisymm ?_ ?_⟩
  · rw [← affine_interior_hull]
    exact Set.mem_image_of_mem _ hi.2.1
  · intro x hx
    have hn : x ≠ F p := by
      rintro rfl
      exact hi.not_vertex ((vertex_iff F).mp hx)
    exact mem_erase.mpr ⟨hn, extremePoints_convexHull_subset hx⟩
  · intro x hx
    obtain ⟨hn, hm⟩ := mem_erase.mp hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hm
    exact (hi.vertex ht (ne_of_apply_ne F hn)).image_affine F

theorem SingleInterior.of_affine (F : PlaneMap) (hi : SingleInterior (P.image F) (F p)) :
    SingleInterior P p := by
  simpa using hi.image_affine F.symm

theorem dense_embedding (ho : Odd h) (hp : p ∈ P) (hh : 3 ≤ h)
    (hd : 3 * h + 2 < 2 * P.card) (F : PlaneMap) (hf : F p = 0) (hs : P.image F ⊆ model h) :
    General P ∧ SingleInterior P p ∧ (lines P).card = 3 * h := by
  have h0 : 0 ∈ P.image F := hf ▸ mem_image_of_mem F hp
  have he := deletion_count ho h0 hs
  rw [card_image_of_injective _ F.injective] at he
  obtain ⟨hg, hi, hm, _⟩ := arbitrary_deletions hh ho h0 hs (by omega)
  refine ⟨by simpa using hg.image_affine F.symm,
    SingleInterior.of_affine F (by rwa [hf]), by rwa [card_lines_affine] at hm⟩

/-- An unconditional test for validity of every proposed deletion set at low counts. -/
theorem classification_iff (hn : threshold ≤ P.card) (hm : 4 * m < 7 * (P.card-1)) :
    (General P ∧ SingleInterior P p ∧ (lines P).card = m) ↔
    (p ∈ P ∧ ∃ h : ℕ, Odd h ∧ m = 3 * h ∧
       ∃ F : PlaneMap, F p = 0 ∧ P.image F ⊆ model h) := by
  constructor
  · rintro ⟨hg, hi, rfl⟩
    obtain ⟨h, he⟩ := classification hn hg hi hm
    exact ⟨hi.1, h, he.odd, he.directions, he.embedding⟩
  · rintro ⟨hp, h, ho, rfl, F, hf, hs⟩
    have hle := card_le_card hs
    rw [card_model ho.pos ho, card_image_of_injective _ F.injective] at hle
    have := threshold_ge
    exact dense_embedding ho hp (by omega) (by omega) F hf hs

/-- Exact description of the minimizers, with the constraints on the left only. -/
theorem extremizers_iff (hn : threshold ≤ P.card) :
    (General P ∧ SingleInterior P p ∧ (lines P).card = 6 * (P.card / 4) + 3) ↔
    (p ∈ P ∧ ∃ F : PlaneMap, F p = 0 ∧ P.image F ⊆ model (orderFor P.card)) := by
  have := threshold_ge
  rw [classification_iff hn (by omega)]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨h, _, he, hs⟩
    rwa [show orderFor P.card = h by unfold orderFor; omega]
  · exact fun he => ⟨_, orderFor_odd _, by unfold orderFor; omega, he⟩

end Directions
