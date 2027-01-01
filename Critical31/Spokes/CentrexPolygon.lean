/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexFive
public import Directions.Reduction.JamisonSigned

/-!
# Classification with one deletion in general position

The exceptional point is necessarily the unique centrex. The equal-direction
theorem identifies the remaining points, including the order of the polygon.
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical

namespace Directions.Critical

variable {P A : Finset ℂ} {o : ℂ} {m : ℕ}

/-- An invertible real affine image of an even regular polygon with its centre. -/
def PolygonWithCenter (P : Finset ℂ) : Prop :=
  4 ≤ P.card - 1 ∧ Even (P.card - 1) ∧
    ∃ F : PlaneMap, P.image F = insert 0 (roots (P.card - 1))

theorem even_order (h : Critical P) : Even (P.card - 1) := by
  obtain ⟨k,hk⟩ := h.odd
  exact ⟨k,by omega⟩

theorem polygon_chart (h : Critical P) (ho : Balanced P o) (hg : General (P.erase o)) :
    ∃ F : PlaneMap, F o = 0 ∧ (P.erase o).image F = roots (P.card-1) := by
  have hn := h.five_le
  by_cases h₅ : P.card = 5
  · rw [h₅]
    exact h.five_chart ho h₅
  have hc : (P.erase o).card = P.card-1 := card_erase_of_mem ho.mem
  have h₁ : 5 ≤ (P.erase o).card := by omega
  have hm : (lines (P.erase o)).card = P.card-1 := by
    have hl := Jet.lower hg (by omega)
    have hu := card_le_card (codes_mono (erase_subset o P))
    rw [← card_lines,← card_lines,h.exact_count] at hu
    omega
  obtain ⟨F,hF⟩ := jamison_equal_five hg h₁ (by omega)
  rw [hm] at hF
  have he : (P.erase o).image F = roots (P.card-1) := eq_of_subset_of_card_le hF
    (by rw [card_roots (by omega : 0 < P.card-1),card_image_of_injective _ F.injective,hc])
  refine ⟨F,?_,he⟩
  have he' := he
  rw [image_erase F.injective] at he'
  apply (ho.image F).zero_of_antipodes
  · rw [← image_erase F.injective]
    exact hg.image_affine F
  · rw [← image_erase F.injective,card_image_of_injective _ F.injective]
    omega
  rw [he']
  intro x hx
  rwa [mem_roots (by omega : 0 < P.card-1),h.even_order.neg_pow,
    ← mem_roots (by omega : 0 < P.card-1)]

theorem polygon_of_erase (h : Critical P) (ho : Balanced P o) (hg : General (P.erase o)) :
    PolygonWithCenter P := by
  obtain ⟨F,hF,he⟩ := h.polygon_chart ho hg
  refine ⟨by have := h.five_le; omega,h.even_order,F,?_⟩
  calc
    P.image F = (insert o (P.erase o)).image F := by rw [insert_erase ho.mem]
    _ = insert 0 (roots (P.card-1)) := by rw [image_insert,he,hF]

/-- A single deletion to general position suffices. No size hypothesis. -/
theorem polygon_of_general (h : Critical P) (hs : A ⊆ P) (hg : General A)
    (hc : P.card ≤ A.card + 1) : PolygonWithCenter P := by
  obtain ⟨o,ho,_⟩ := h.center
  have hn := h.five_le
  apply h.polygon_of_erase ho
  rwa [ho.general_erase hs hg (by omega) hc]

private theorem root_budget (hm : 4 ≤ m) (he : Even m) :
    (codes (insert 0 (roots m))).card ≤ m := by
  have hp : 0 < m := by omega
  have hs : codes (insert 0 (roots m)) ⊆ roots m := by
    intro d hd
    obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_codes.mp hd
    rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
    · exact False.elim (hxy rfl)
    · rw [zero_sub,code_neg,code_unit (roots_unit hp hy),sq]
      exact mul_mem_roots hp hy hy
    · rw [sub_zero,code_unit (roots_unit hp hx),sq]
      exact mul_mem_roots hp hx hx
    rw [code_chord (roots_unit hp hx) (roots_unit hp hy) hxy,
      mem_roots hp,he.neg_pow,← mem_roots hp]
    exact mul_mem_roots hp hx hy
  exact (card_le_card hs).trans (card_roots hp).le

theorem PolygonWithCenter.deletion (h : PolygonWithCenter P) :
    ∃ o ∈ P, General (P.erase o) := by
  obtain ⟨hm,_,F,hF⟩ := h
  have hp : 0 < P.card-1 := by omega
  have hx : (0:ℂ) ∈ P.image F := hF.symm ▸ mem_insert_self _ _
  obtain ⟨o,ho,he⟩ := mem_image.mp hx
  have hz : (0:ℂ) ∉ roots (P.card-1) := fun hu => by
    have := roots_unit hp hu
    simp at this
  have hs : (P.erase o).image F ⊆ roots (P.card-1) := by
    rw [image_erase F.injective,hF,he,erase_insert hz]
  refine ⟨o,ho,(Wiring.dense_polygon hp ?_ hs).1⟩
  rw [card_erase_of_mem ho]
  omega

theorem PolygonWithCenter.critical (h : PolygonWithCenter P) : Critical P := by
  obtain ⟨o,ho,hg⟩ := h.deletion
  obtain ⟨hm,he,F,hF⟩ := h
  refine ⟨?_,?_,?_⟩
  · obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp
      (show 2 < (P.erase o).card by rw [card_erase_of_mem ho]; omega)
    intro hn
    exact hg x hx y hy z hz hxy hxz hyz (hn.subset
      (Set.insert_subset (mem_erase.mp hx).2 (Set.insert_subset (mem_erase.mp hy).2
        (Set.singleton_subset_iff.mpr (mem_erase.mp hz).2))))
  · obtain ⟨k,hk⟩ := he
    exact ⟨k,by omega⟩
  rw [card_lines,← card_codes_affine F P,hF]
  exact root_budget hm he

theorem polygon_iff :
    PolygonWithCenter P ↔ Critical P ∧ ∃ A ⊆ P, General A ∧ P.card ≤ A.card+1 := by
  constructor
  · intro h
    obtain ⟨o,ho,hg⟩ := h.deletion
    exact ⟨h.critical,_,erase_subset o P,hg,(card_erase_add_one ho).ge⟩
  rintro ⟨h,A,hs,hg,hc⟩
  exact h.polygon_of_general hs hg hc

theorem polygon_iff_erase (h : Critical P) (ho : Balanced P o) :
    PolygonWithCenter P ↔ General (P.erase o) := by
  refine ⟨fun hp => ?_, h.polygon_of_erase ho⟩
  obtain ⟨_,A,hs,hg,hc⟩ := polygon_iff.mp hp
  have hn := h.five_le
  rwa [ho.general_erase hs hg (by omega) hc]

end Directions.Critical
