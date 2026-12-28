module

public import Directions.Conic.SpinFrame

/-!
# Pulling the chords of a circle back to the original slope order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring
variable {P Q V X : Finset ℂ} {A E : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z p q : ℂ} {a b c : ℝ} {i j k n m D W : ℕ} {F : PlaneMap}

def At (P : Finset ℂ) (i : ℕ) (a : ℝ) := ∃ x y, Edge P i x y ∧ slope x y=a

theorem exists_at (h : (holes P i).card<P.card) : ∃ a, At P i a := by
  obtain ⟨x,hx,hh⟩ := not_subset.mp
    (show ¬P⊆holes P i from fun e => h.not_ge (card_le_card e))
  have hn : active P i x := by_contra fun he => hh (mem_filter.mpr ⟨hx,he⟩)
  exact ⟨_,_,_,hn.next,rfl⟩

theorem At.eq (h : At P i a) (he : Edge P i x y) : slope x y=a := by
  obtain ⟨p,q,hp,rfl⟩ := h
  exact he.same hp

theorem At.less (h : At P i a) (he : At P j b) (hi : i<j) : a<b := by
  obtain ⟨x,y,hx,rfl⟩ := h
  obtain ⟨p,q,hp,rfl⟩ := he
  exact hx.tick_lt hp hi

theorem At.outer (h : At P i a) (he : At P (i+1) b) (h' : At P j c)
    (h₁ : c≠a) (h₂ : c≠b) : c<a ∨ b<c := by
  obtain ⟨x,y,hx,rfl⟩ := h'
  have hv : At P j (slope x y) := ⟨x,y,hx,rfl⟩
  have h₃ : j≠i := fun e => h₁ (h.eq (e ▸ hx))
  have h₄ : j≠i+1 := fun e => h₂ (he.eq (e ▸ hx))
  rcases lt_or_gt_of_ne h₃ with h₅|h₅
  · exact .inl (hv.less h h₅)
  exact .inr (he.less hv (by omega))

theorem represented (hP : Regular P) (h : z ∈ codes (P.image F)) :
    ∃ j c, At P j c ∧ phase F c=z := by
  rw [codes_affine] at h
  obtain ⟨⟨x,y⟩,he,rfl⟩ := mem_image.mp h
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp he
  have hu : Edge P (tick P y x) y x := ⟨hy,hx,hn.symm,rfl⟩
  exact ⟨_,_,⟨y,x,hu,rfl⟩,phase_affine F hn (hP.fan_edge hu)⟩

end Turn

end Directions
