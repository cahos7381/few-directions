module

public import Directions.NearMinimum.RidgeRowsOne

/-!
# Recovering a product set from the valid entries
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}
namespace Board
variable {e₀ : G × G} {w₀ : Color}
open scoped Pointwise
variable {A' B' Y' X' W' S' : Finset G} {a' b' x' y' z' : G}

structure Cover (A X W : Finset G) (d : ℕ) : Prop where
  left : ∀ a ∈ A, (translate a X \ W).card ≤ d
  right : ∀ x ∈ X, (translate x A \ W).card ≤ d
  holes : ∀ z ∉ W, (A.filter (fun a => z/a ∈ X)).card ≤ 2*d

omit [CommGroup G] in
theorem diff_triangle (A B C : Finset G) : (A \ C).card ≤ (A \ B).card+(B \ C).card := by
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro x hx
  obtain ⟨ha,hc⟩ := mem_sdiff.mp hx
  by_cases h : x ∈ B
  · exact mem_union_right _ (mem_sdiff.mpr ⟨h,hc⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩)

theorem shifted : a' ∈ translate b' X' ↔ a'/b' ∈ X' := by
  rw [mem_translate_inv,div_eq_mul_inv,mul_comm]

namespace Cover

variable (cv : Cover A' X' W' d)
include cv

theorem gaps (hc : W'.card+d ≤ X'.card+s) (ha : a' ∈ A') :
    (W' \ translate a' X').card ≤ s := by
  have ht := cv.left _ ha
  have h₁ := card_sdiff_add_card_inter (translate a' X') W'
  have h₂ := card_sdiff_add_card_inter W' (translate a' X')
  rw [inter_comm,card_translate] at h₁
  omega

theorem lower (hc : W'.card+d ≤ X'.card+s) (hx : x' ∈ X') (hb : b' ∈ A') :
    A'.card-(d+s) ≤ (A'.filter (fun a => a*x'/b' ∈ X')).card := by
  have he : (A'.filter (fun a => ¬a*x'/b' ∈ X')).card ≤ d+s := by
    apply le_trans _ ((diff_triangle (translate x' A') W' (translate b' X')).trans
      (Nat.add_le_add (cv.right _ hx) (cv.gaps hc hb)))
    apply card_le_card_of_injOn (fun a => x'*a)
    · intro a ha
      obtain ⟨ha,he⟩ := mem_filter.mp ha
      exact mem_sdiff.mpr ⟨mem_translate ha,fun h => he (by rwa [mul_comm,←shifted])⟩
    exact fun _ _ _ _ h => mul_left_cancel h
  have := card_filter_add_card_filter_not (s:=A') (fun a => a*x'/b' ∈ X')
  omega

end Cover

end Board

end CompleteViews

end Directions
