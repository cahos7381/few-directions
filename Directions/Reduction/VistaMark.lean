module

public import Directions.Reduction.VistaSphere

/-!
# Marking nearest samples for roots on the projective line
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Vista

open scoped Classical
open Wiring Jet Polynomial
variable {P A : Finset ℂ} {x y z p q a b t u v : ℂ} {n m k h : ℕ}
  {W : ℂ → ℝ[X]} {Z F G : ℂ[X]}
variable {Q R : ℝ[X][X]}


variable {T : Multiset (Option ℂ)} {f : ℂ → ℂ} {g : Option ℂ → ℂ}

def Nearest (P : Finset ℂ) (f : ℂ → ℂ) (g : Option ℂ → ℂ) :=
  ∀ w, g w ∈ P ∧ ∀ x ∈ P, distTo (f (g w)) w ≤ distTo (f x) w

def free (P : Finset ℂ) (T : Multiset (Option ℂ)) (g : Option ℂ → ℂ) :=
  P \ T.toFinset.image g

theorem assign (hn : P.Nonempty) (f : ℂ → ℂ) : ∃ g, Nearest P f g := by
  have h (w) := P.exists_min_image (fun x => distTo (f x) w) hn
  choose g hg hm using h
  exact ⟨g,fun w => ⟨hg w,hm w⟩⟩

theorem free_bound (P : Finset ℂ) (T : Multiset (Option ℂ)) (g : Option ℂ → ℂ) :
    P.card ≤ (free P T g).card + T.card := by
  have hb := (card_image_le (s:=T.toFinset) (f:=g)).trans T.toFinset_card_le
  have hs : P ⊆ free P T g ∪ T.toFinset.image g := by
    intro x hx
    by_cases h : x ∈ T.toFinset.image g
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  exact ((card_le_card hs).trans (card_union_le ..)).trans (Nat.add_le_add_left hb _)

theorem free_sep (h : Nearest P f g) (hx : x ∈ free P T g) {w : Option ℂ} (hw : w ∈ T) :
    g w ∈ P ∧ x ≠ g w ∧ chord (f x) (f (g w)) ≤ 2 * distTo (f x) w := by
  obtain ⟨hx,hne⟩ := mem_sdiff.mp hx
  obtain ⟨hm,hl⟩ := h w
  refine ⟨hm,fun he => hne (mem_image.mpr ⟨w,Multiset.mem_toFinset.mpr hw,he.symm⟩),?_⟩
  exact (through _ _ w).trans (by linarith [hl _ hx])

theorem reserve (hp : Regular P) (hq : Table P Q) (hP : 0 < P.card) (z : ℂ)
    (g : Option ℂ → ℂ) :
    3*P.card ≤ (free P (projective (radial Q z) (2*deficit P)) g).card +
      2*(lines P).card + 2 := by
  have h := free_bound P (projective (radial Q z) (2*deficit P)) g
  rw [root_count (F:=radial Q z) (hq.1.2 (C (-z)) (by simp))] at h
  have hc := Jet.count hp hP
  rw [Turn.slope_count hp] at hc
  omega

end Vista

end Directions
