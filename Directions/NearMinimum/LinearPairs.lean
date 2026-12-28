module

public import Directions.NearMinimum.LinearGrid
public import Directions.Occupancy.GridFans

/-!
# Packing the common directions seen from two points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound

open Grid Strips

variable {A T : Finset ℂ} {p q : ℂ} {x y : ℂ → ℂ} {L D t : ℕ}
  {i : ℂ × ℂ} {U : Finset ℝ} {R : ℂ × ℂ → Pt → Prop}

def shared (A : Finset ℂ) (p q : ℂ) := A.image (fan p) ∩ A.image (fan q)

theorem share (A : Finset ℂ) (p q : ℂ) :
    ∃ x y : ℂ → ℂ, (∀ d ∈ shared A p q, x d ∈ A ∧ fan p (x d) = d) ∧
      ∀ d ∈ shared A p q, y d ∈ A ∧ fan q (y d) = d := by
  choose! x hx using fun d (hd : d ∈ shared A p q) => mem_image.mp (mem_inter.mp hd).1
  choose! y hy using fun d (hd : d ∈ shared A p q) => mem_image.mp (mem_inter.mp hd).2
  exact ⟨x,y,hx,hy⟩

def Cells (t : ℕ) (U : Finset ℝ) (L : ℕ) (R : ℂ × ℂ → Pt → Prop) (i : ℂ × ℂ) : Prop :=
  ∃ W ⊆ U ×ˢ U, (W.image (box U U L L)).card ≤ 8*(U.card/L+1) ∧
    t ≤ W.card+5 ∧ ∀ a ∈ W, R i a

theorem cells_of_bridge {f g z : ℂ → ℝ} (hl : 0 < L) (ht : t ≤ T.card+5)
    (hf : ∀ d ∈ T, f d ∈ U) (hg : ∀ d ∈ T, g d ∈ U) (hi : Set.InjOn f ↑T)
    (h₁ : Curve T f z) (h₂ : Curve T g z) (hn : ∀ w, ∃ d ∈ T, z d ≠ w)
    (hr : ∀ d ∈ T, R i (f d,g d)) : Cells t U L R i := by
  have hb := bridge hf hg hl hl h₁ h₂ hn
  refine ⟨_,image_subset_iff.mpr (fun d h => mem_product.mpr ⟨hf _ h,hg _ h⟩),
    hb.trans (by omega),?_,?_⟩
  · rwa [card_image_of_injOn (fun _ ha _ hb he => hi ha hb (congrArg Prod.fst he))]
  intro a ha
  obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
  exact hr d hd

theorem Size.pairs (h : Size D A.card (codes A).card)
    (hu : U.card ≤ (codes A).card)
    (hc : 7 ≤ t → ∀ L, 0 < L → ∀ i ∈ A ×ˢ A, Cells t U L R i)
    (hd : ∀ a b : Pt, a ≠ b → ∀ J ⊆ A ×ˢ A, (∀ i ∈ J, R i a ∧ R i b) → J.card ≤ 12) :
    8*D^2*t ≤ (codes A).card := by
  let L := 96*D^2
  have hpos := h.pos
  have hl : 0 < L := by unfold L;positivity
  by_cases ht : 7 ≤ t
  case neg =>
    have := Nat.mul_le_mul_left (8*D^2) (by omega : t ≤ 7)
    linarith only [this,h.span,Nat.zero_le (D^2)]
  choose! W hW hb hn hr using (fun i hi => (show ∃ W ⊆ U ×ˢ U,
    (W.image (box U U L L)).card ≤ 8*(U.card/L+1) ∧
    t ≤ W.card+5 ∧ ∀ a ∈ W, R i a from hc ht L hl i hi))
  let s := t-(8*(U.card/L+1)+5)
  have hw : ∀ i ∈ A ×ˢ A, ((W i).image (box U U L L)).card+s ≤ (W i).card := by
    intro i hi
    have := card_image_le (f := box U U L L) (s := W i)
    have := hn i hi
    have := hb i hi
    unfold s
    omega
  have hs := pack hl hl hW hw hr hd
  rw [card_product] at hs
  exact h.segment hu hs

end LinearBound

end Directions
