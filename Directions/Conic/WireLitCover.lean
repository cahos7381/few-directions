module

public import Directions.Conic.WireCert

/-!
# Covering a positive fraction of all pairs by marked vertices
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

variable {R : ℕ}

def litSquare (P : Finset ℂ) (R : ℕ) := ∑ X∈litFamily P R,(lamps P X).card^2

theorem paired_lower (hP : Regular P) (R : ℕ) :
    2*(certified P R).card ≤ P.card^2+litSquare P R := by
  let A := certified P R
  let D := (litFamily P R).biUnion fun X => lamps P X ×ˢ lamps P X
  have hd : D.card≤litSquare P R := by
    simpa only [D,litSquare,card_product,sq] using
      card_biUnion_le (s:=litFamily P R) (t:=fun X => lamps P X ×ˢ lamps P X)
  have hu : A ∪ A.image Prod.swap ⊆ P ×ˢ P := by
    intro u hu
    rcases mem_union.mp hu with h|h
    · exact (mem_filter.mp h).1
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hv).1
    exact mem_product.mpr ⟨hb,ha⟩
  have hi : A ∩ A.image Prod.swap ⊆ D := by
    intro u hu
    obtain ⟨hu,h⟩ := mem_inter.mp hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact Certified.pair hP (mem_filter.mp hu).2 (mem_filter.mp hv).2
  have he := card_union_add_card_inter A (A.image Prod.swap)
  rw [card_image_of_injective _ Prod.swap_injective] at he
  have hg := card_le_card hu
  rw [card_product,←sq] at hg
  have := card_le_card hi
  change 2*A.card≤_
  omega

theorem lit_coverage (hP : Regular P) (hm : (slopeSet P).card≤P.card+k)
    (hr : 10^6≤r) (hr' : R+2890≤r) (hn : 10^5*(r+213)^2*(k+10)≤P.card) :
    9*P.card^2≤10*litSquare P R := by
  have ht : 2*(r+193)+20≤P.card := by
    have hh := Nat.le_mul_of_pos_right (10^5*(r+213)^2) (by omega : 0<k+10)
    nlinarith only [hh,hn,Nat.zero_le r]
  have he := intact_all_card hP hm ht
  have ha : 1000*(intactAll P (r+193)).card≥999*P.card^2 := by
    linarith only [he,Nat.mul_le_mul_left P.card hn]
  have hb : 99*(intactAll P (r+193)).card ≤ 100*(certified P R).card := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<r)
    have hc := certified_mass hP hr'
    linarith only [hc,Nat.mul_le_mul_right (intactAll P (r+193)).card
      (by omega : 289000≤r)]
  linarith only [ha,hb,paired_lower hP R,Nat.zero_le (P.card^2)]

end Wiring

end Directions
