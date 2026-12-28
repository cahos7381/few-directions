module

public import Directions.Conic.WireSamples

/-!
# Reversing a certified pair while keeping its time in the prescribed set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

variable {R T L H W D B₁ : ℕ} {I : Finset ℕ} {a₀ a₁ : ℕ × ℂ}
namespace Local

def counted (P : Finset ℂ) (I : Finset ℕ) (R t : ℕ) :=
  (I ×ˢ P).filter fun a => Accepts P R (a.1+t) a.2

def exchange (P : Finset ℂ) (t : ℕ) (a : ℕ × ℂ) := (a.1,next P (a.1+t) a.2)

def entry (P : Finset ℂ) (t : ℕ) (a : ℕ × ℂ) := (a.2,next P (a.1+t) a.2)

theorem invert (hP : Regular P) (t : ℕ) (a : ℕ × ℂ) :
    exchange P t (exchange P t a)=a := by simp [exchange,hP.reverse]

theorem count_two (hP : Regular P) (I : Finset ℕ) (R t : ℕ) :
    2*(counted P I R t).card ≤ I.card*P.card+litSquare P R := by
  let C := counted P I R t
  let F := C.image (exchange P t)
  let D := (litFamily P R).biUnion fun X => lamps P X ×ˢ lamps P X
  have hd : D.card≤litSquare P R := by
    simpa only [D,litSquare,card_product,sq] using
      card_biUnion_le (s:=litFamily P R) (t:=fun X => lamps P X ×ˢ lamps P X)
  have he : F.card=C.card :=
    card_image_of_injective _ (Function.LeftInverse.injective (show
      Function.LeftInverse (exchange P t) (exchange P t) from invert hP t))
  have ha : C ∪ F ⊆ I ×ˢ P := by
    intro a h
    rcases mem_union.mp h with h|h
    · exact (mem_filter.mp h).1
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    obtain ⟨hi,hp⟩ := mem_product.mp (mem_filter.mp hb).1
    exact mem_product.mpr ⟨hi,next_mem hp _⟩
  have hb : (C ∩ F).card ≤ D.card := by
    apply card_le_card_of_injOn (entry P t)
    · intro a h
      obtain ⟨hc,hf⟩ := mem_inter.mp h
      obtain ⟨b,hb,he⟩ := mem_image.mp hf
      have hi : exchange P t a=b := by rw [←he,invert hP]
      rw [←hi] at hb
      have hh := (mem_filter.mp hb).2.2
      simp only [exchange,hP.reverse] at hh
      exact Certified.pair hP (mem_filter.mp hc).2.2 hh
    intro a h b h' he'
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he'
    have hu := (mem_filter.mp (mem_inter.mp h).1).2.1
    have hv := (mem_filter.mp (mem_inter.mp h').1).2.1
    rw [h₂,h₁] at hu
    exact Prod.ext (Nat.add_right_cancel (hu.index hv)) h₁
  have hh := card_union_add_card_inter C F
  have h := card_le_card ha
  rw [card_product] at h
  change 2*C.card≤_
  omega

end Local

end Wiring

end Directions
