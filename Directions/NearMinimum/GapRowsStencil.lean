module

public import Directions.NearMinimum.GapRowsRebase

/-!
# Row validity and the missing products in a parameter group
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

variable {U' V' H' M' Q' R' : Finset G} {u' v' m' q' : G}

def three (e : G × G) : Finset G := {1,e.1,e.2}

theorem three_one (e : G × G) : (1:G) ∈ three e := by simp [three]

theorem misses (hg : IsFiniteSubgroup H') (ha : A' ⊆ H')
    (hw : Supports A' X' W' e₀) (a) (h : a ∈ A') :
    H' \ W' ⊆ translate a (H' \ X') ∪ translate (a*a) (three e₀) := by
  intro q hq
  obtain ⟨hq,hn⟩ := mem_sdiff.mp hq
  by_cases hx : q/a ∈ X'
  · apply mem_union_right
    have ht : q/a ∈ translate a (three e₀) := by
      have hv := hw a h _ hx (by rwa [mul_div_cancel])
      rcases hv with h₁|h₁|h₁
      · rw [h₁]
        exact self_mem_translate (three_one e₀)
      · rw [h₁,mul_comm]
        exact mem_translate (by simp [three])
      rw [h₁,mul_comm]
      exact mem_translate (by simp [three])
    rw [←translate_trans]
    exact shifted.mpr ht
  exact mem_union_left _ (shifted.mpr (mem_sdiff.mpr ⟨hg.div_mem hq (ha h),hx⟩))

theorem many_products (hg : IsFiniteSubgroup H') (hsq : SquareBound G)
    (ha : A' ⊆ H') (hw : Supports A' X' W' e₀)
    (hl : (H' \ X').card + 6 < A'.card) : H' ⊆ W' := by
  intro z hz
  by_contra h
  have h₁ := hw.holes h hsq
  have h₂ : (A'.filter (fun a => z/a ∉ X')).card ≤ (H' \ X').card :=
    card_le_card_of_injOn (z / ·)
      (fun _ h => mem_sdiff.mpr ⟨hg.div_mem hz (ha (mem_filter.mp h).1),(mem_filter.mp h).2⟩)
      (fun _ _ _ _ he => div_right_inj.mp he)
  have h₃ := card_filter_add_card_filter_not (s:=A') (fun a => z/a ∈ X')
  omega

theorem minus_three (hg : IsFiniteSubgroup H') (ha : A' ⊆ X') (hx : X' ⊆ H')
    (hv : V'.card=3) (hs : V' ⊆ H') (hw : ∀ a ∈ A', ∀ v ∈ V', v*a ∈ X') :
    A'.card ≤ fullSize X'.card (H' \ X').card := by
  have ht := card_le_card hx
  unfold fullSize
  split
  · exact card_le_card ha
  next h =>
    obtain ⟨m,hm⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hm
    have h₁ : V'.card ≤ (H' \ A').card := by
      apply card_le_card_of_injOn (m / ·) _ (fun _ _ _ _ he => div_right_inj.mp he)
      intro v h
      exact mem_sdiff.mpr ⟨hg.div_mem hm (hs h),fun ha =>
        hn (by simpa only [mul_div_cancel] using hw _ ha v h)⟩
    rw [card_sdiff_of_subset (ha.trans hx)] at h₁
    rw [card_sdiff_of_subset hx]
    omega

end Board

end CompleteViews

end Directions
