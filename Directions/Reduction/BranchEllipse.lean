module

public import Directions.Reduction.BranchInvolution

/-!
# No large-set hypothesis for the sharp conic case
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Branch

open scoped Pointwise Classical
open Energy
variable {G : Type*} [CommGroup G] [DecidableEq G] {A H : Finset G} {x y z : G}
  {P : Finset ℂ} {n m h : ℕ}


open Wiring Jet Corners

theorem circle (hu : ∀ x ∈ P, ‖x‖ = 1) (h1 : 1 ∈ P) (hn : 5 ≤ P.card)
    (hm : 2*(codes P).card+4 ≤ 3*P.card) : P ⊆ Directions.roots (codes P).card := by
  obtain ⟨S, rfl⟩ := exists_lift hu
  rw [card_codes_units hu, card_coords] at hm
  rw [card_coords] at hn
  have hs : (1 : ℂˣ) ∈ S := mem_coords.mp h1
  obtain ⟨hh,hsub,hd,he⟩ := strict_product square_bound_units hs (by omega) hm
  have hp := card_pos.mpr hh.nonempty
  have h : OneLayer (coords S) (S/S).card := by
    refine ⟨?_,?_,?_⟩
    · rw [← hh.coords_eq_roots]
      exact coords_mono hsub
    · rw [card_coords]
      exact hd
    · rw [codes_units hu, he, hh.coords_eq_roots, neg_roots]
  rw [h.card hp]
  exact h.sub

theorem ellipse (he : OnEllipse P) (hn : 5 ≤ P.card)
    (hm : 2*(lines P).card+4 ≤ 3*P.card) : fits P := by
  obtain ⟨F,hu⟩ := he
  have hb : ∀ y∈P.image F, ‖y‖=1 := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hu x hx
  obtain ⟨G,-,hG,h₁⟩ := normalize_circle hb (card_pos.mp
    (by rw [card_image_of_injective _ F.injective];omega))
  let L := F.trans G
  have hc : ∀ y∈P.image L, ‖y‖=1 := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (hG _).trans (hu x hx)
  have h₁' : 1∈P.image L := by rw [image_image] at h₁;exact h₁
  have hq : (P.image L).card=P.card := card_image_of_injective _ L.injective
  have hf : (codes (P.image L)).card=(lines P).card := by rw [card_codes_affine,card_lines]
  refine ⟨L,?_⟩
  rw [← hf]
  exact circle hc h₁' (by omega) (by omega)

theorem conic (hg : General P) (hn : 5 ≤ P.card) (he : OnConic P)
    (hm : 2*(lines P).card+4 ≤ 3*P.card) : fits P := by
  rcases NormalConic.of_onConic hg hn he with h|⟨F,h⟩
  · exact ellipse h hn hm
  have hu : 2*(P.image F).card ≤ (codes (P.image F)).card + 4 := by
    rcases h with h|h
    · apply le_trans _ (Nat.add_le_add_left (by decide : 3 ≤ 4) _)
      exact para_lower (by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        exact h y hy)
    exact hyper_lower (by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact h y hy)
  rw [card_image_of_injective _ F.injective,card_codes_affine,← card_lines] at hu
  omega

end Branch

end Directions
