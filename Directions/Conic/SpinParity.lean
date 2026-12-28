module

public import Directions.Conic.SpinCount

/-!
# Unmatched points have the parity of the whole set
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

theorem even_steps (hP : Regular P) (i : ℕ) :
    ∃ k, P.card=(holes P i).card+2*k := by
  let B := P.filter fun p => active P i p
  let L := B.filter fun p => p.re < (Wiring.next P i p).re
  have he : L.image (Wiring.next P i) = B.filter fun p => ¬p.re < (Wiring.next P i p).re := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨hy,hl⟩ := mem_filter.mp hy
      have hc : active P i y := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hc.next.snd,_,hc.next.flip⟩,
        by rw [hP.reverse];exact hl.not_gt⟩
    intro hx
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    have hc : active P i x := (mem_filter.mp hx).2
    have hl := lt_of_le_of_ne (not_lt.mp hn) (hP.re_ne hc.next.fst hc.next.snd hc.next.ne).symm
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_filter.mpr ⟨hc.next.snd,_,hc.next.flip⟩,
      by rw [hP.reverse];exact hl⟩,hP.reverse _ _⟩
  have h₁ := card_filter_add_card_filter_not (s:=B) (fun p => p.re < (Wiring.next P i p).re)
  rw [←he,card_image_of_injective _ (hP.next_inj i)] at h₁
  have h₂ := card_filter_add_card_filter_not (s:=P) (active P i)
  change L.card + L.card=B.card at h₁
  change B.card + (holes P i).card=P.card at h₂
  exact ⟨L.card,by omega⟩

end Turn

end Directions
