module

public import Directions.Margin.Mantle27TorusSlice

/-!
# Orders twice an odd number with arbitrary second scale
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

variable {S : Finset (ℂ × ℂ)} {m : ℕ} {v d e f D : ℂ}

theorem torsion_twin_twice_32 (hm : Odd m)
    (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1 ∈ Directions.roots (2*m))
    (hy : ∀ p ∈ S, p.2 ∈ Directions.roots (2*m))
    (he : ∀ p ∈ S, ((-1)*p.1^2+2*p.1+(-1))*(d*p.2^2+e*p.2+f)=D*p.1*p.2) :
    S.card ≤ 32 := by
  let T := S.filter (fun p => p.2^m = 1)
  let U := S.filter (fun p => ¬p.2^m = 1)
  have ht : T.card ≤ 16 :=
    Dyadic.anchored_slice hm (.inl rfl) hd hf hD
      (fun p hp => Polar.half_sign hm.pos (hx p (mem_filter.mp hp).1))
      (fun p hp => (mem_filter.mp hp).2)
      (fun p hp => he p (mem_filter.mp hp).1)
  have hu : U.card ≤ 16 :=
    Dyadic.anchored_slice hm (.inr rfl) hd hf hD
      (fun p hp => Polar.half_sign hm.pos (hx p (mem_filter.mp hp).1))
      (fun p hp => (Polar.half_sign hm.pos (hy p (mem_filter.mp hp).1)).resolve_left
        (mem_filter.mp hp).2)
      (fun p hp => he p (mem_filter.mp hp).1)
  have hcard : T.card + U.card = S.card :=
    card_filter_add_card_filter_not (s:=S) (fun p => p.2^m = 1)
  omega

theorem torsion_twin_twice_scaled (hm : Odd m)
    (hv : v ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hs : Scaled S Prod.fst Prod.snd (2*m) 1 v)
    (he : ∀ p ∈ S, ((-1)*p.1^2+2*p.1+(-1))*(d*p.2^2+e*p.2+f)=D*p.1*p.2) :
    S.card ≤ 32 := by
  let g (p : ℂ × ℂ) := (p.1,v*p.2)
  have hi : Function.Injective g := by
    intro p q h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext h₁ (mul_left_cancel₀ hv h₂)
  rw [← card_image_of_injective S hi]
  apply torsion_twin_twice_32 (e:=e) hm (div_ne_zero hd hv) (mul_ne_zero hf hv) hD
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    simpa only [g,one_mul] using (hs q hq).1
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact (hs q hq).2
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  simp only [g]
  field_simp
  linear_combination he q hq

end Directions.Biquad
