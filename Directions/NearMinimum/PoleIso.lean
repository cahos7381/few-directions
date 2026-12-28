module

public import Directions.NearMinimum.AxisNormal

/-!
# Affine rigidity for configurations with at most two exceptional points

Five surviving circle points identify the conic. We allow up to two
of the original vertices to land outside the circle before passing
to the five-point argument.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Symmetry

variable {P Q A : Finset ℂ} {F : PlaneMap} {p x : ℂ} {h : ℕ}

structure PoleIso (F : PlaneMap) : Prop where
  zero : F 0 = 0
  form : F = rotation (F 1) ∨ F = reflection (F 1)
  norm : ∀ z, ‖F z‖ = ‖z‖

theorem PoleIso.neg (a : PoleIso F) (z : ℂ) : F (-z) = -F z := by
  rw [affine_linear F (-z),map_neg,a.zero,add_zero,affine_linear F z,a.zero,add_zero]

theorem pole_iso (hs : A ⊆ P) (hc : 7 ≤ A.card) (hu : ∀ z ∈ A, ‖z‖ = 1)
    (hq : ∀ y ∈ Q, y = p ∨ y = -p ∨ ‖y‖ = 1) (he : P.image F = Q) :
    PoleIso F := by
  let B := A.erase (F.symm p)
  let S := B.erase (F.symm (-p))
  have h₁ : A.card - 1 ≤ B.card := pred_card_le_card_erase
  have h₂ : B.card - 1 ≤ S.card := pred_card_le_card_erase
  have hsize : 5 ≤ S.card := by omega
  have ht : S ⊆ A := (erase_subset ..).trans (erase_subset ..)
  have ha : ∀ z ∈ S, ‖z‖ = 1 := fun z hz => hu z (ht hz)
  have hb : ∀ z ∈ S, ‖F z‖ = 1 := by
    intro z hz
    have hq' := hq _ (he ▸ mem_image_of_mem F (hs (ht hz)))
    rw [← F.eq_symm_apply,← F.eq_symm_apply] at hq'
    exact (hq'.resolve_left (mem_erase.mp (mem_erase.mp hz).2).1).resolve_left (mem_erase.mp hz).1
  have hf := fixed_centre F hsize ha hb
  have ho := orthogonal F hf hsize ha hb
  refine ⟨hf,ho,?_⟩
  have hne : F 1 ≠ 0 := hf ▸ F.injective.ne one_ne_zero
  have h (z : ℂ) : ‖F z‖ = ‖F 1‖ * ‖z‖ := by
    rcases ho with e|e
    · conv => lhs; rw [e,rotation_apply hne,norm_mul]
    conv => lhs; rw [e,reflection_apply hne,norm_mul,norm_conj]
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < S.card by omega)
  have hn := hb z hz
  rw [h,ha _ hz,mul_one] at hn
  exact fun w => by rw [h,hn,one_mul]

theorem solo_shape (hh : 0 < h) (p : ℂ) :
    ∀ z ∈ Solo.config h p, z = p ∨ z = -p ∨ ‖z‖ = 1 := by
  intro z hz
  rcases mem_insert.mp hz with e|e
  · exact Or.inl e
  exact Or.inr (Or.inr (roots_unit hh e))

theorem roots_pair (hh : 2 < h) (he : Even h) (x : ℂ) :
    ∃ t ∈ (roots h).erase x, -t ∈ (roots h).erase x := by
  have hp : 0 < h := by omega
  have hc := card_roots hp
  have h₁ := pred_card_le_card_erase (s := roots h) (a := x)
  have h₂ := pred_card_le_card_erase (s := (roots h).erase x) (a := -x)
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (((roots h).erase x).erase (-x)).card by omega)
  obtain ⟨hn,ht⟩ := mem_erase.mp ht
  exact ⟨t,ht,mem_erase.mpr ⟨fun e => hn (neg_eq_iff_eq_neg.mp e),
    Moving.neg_root hp he (mem_erase.mp ht).2⟩⟩

end Directions
